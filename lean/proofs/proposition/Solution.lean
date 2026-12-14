import Target

private lemma row_separation {h w : ℕ} {tiles : Finset SquareTile} {a b : SquareTile}
    (tiling : SquareTiling h w tiles) (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    {y : ℝ} (hya : a.bottom ≤ y ∧ y < a.bottom + a.side)
    (hyb : b.bottom ≤ y ∧ y < b.bottom + b.side) :
    a.left + a.side ≤ b.left ∨ b.left + b.side ≤ a.left := by
  by_contra! hoverlap
  obtain ⟨has, hal, hab, haw, hah⟩ := tiling.1 a ha
  obtain ⟨hbs, hbl, hbb, hbw, hbh⟩ := tiling.1 b hb
  let x := max a.left b.left
  have haSide : (0 : ℝ) < a.side := by exact_mod_cast has
  have hbSide : (0 : ℝ) < b.side := by exact_mod_cast hbs
  have hxA : x < a.left + a.side := max_lt (by linarith) hoverlap.1
  have hxB : x < b.left + b.side := max_lt hoverlap.2 (by linarith)
  obtain ⟨c, _, hunique⟩ := tiling.2 x y
    (hal.trans (le_max_left _ _)) (hxA.trans_le haw)
    (hab.trans hya.1) (hya.2.trans_le hah)
  have hac := hunique a ⟨ha, le_max_left _ _, hxA, hya.1, hya.2⟩
  have hbc := hunique b ⟨hb, le_max_right _ _, hxB, hyb.1, hyb.2⟩
  exact hne (hac.trans hbc.symm)

private lemma integral_cover_at_nat_x {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) {y : ℝ} (hy : 0 ≤ y) (hyh : y < h)
    (n : ℕ) (hn : n < w) :
    ∃ t ∈ tiles, t.covers n y ∧ ∃ k : ℕ, t.left = k := by
  induction n with
  | zero =>
    have hw : (0 : ℝ) < w := by exact_mod_cast hn
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := tiling.2 0 y le_rfl hw hy hyh
    have hz := (tiling.1 t ht).2.1
    exact ⟨t, ht, by simpa using hc, 0, by simpa using le_antisymm hc.1 hz⟩
  | succ n ih =>
    obtain ⟨a, ha, hac, k, hk⟩ := ih (by omega)
    have hcast : (n.succ : ℝ) = (n : ℝ) + 1 := Nat.cast_succ _
    have haBound : n < k + a.side := by
      have hc := hac.2.1
      rw [hk, ← Nat.cast_add] at hc
      exact_mod_cast hc
    by_cases hsame : n + 1 < k + a.side
    · have hsameR : (n.succ : ℝ) < ((k + a.side : ℕ) : ℝ) := by exact_mod_cast hsame
      refine ⟨a, ha, ⟨?_, ?_, hac.2.2⟩, k, hk⟩
      · rw [hcast]
        linarith [hac.1]
      · simpa only [hk, Nat.cast_add, Nat.cast_succ, Nat.cast_one] using hsameR
    · have haRight : a.left + a.side = (n.succ : ℝ) := by
        rw [hk, ← Nat.cast_add]
        exact_mod_cast (show k + a.side = n.succ by omega)
      have hnR : (n.succ : ℝ) < w := by exact_mod_cast hn
      obtain ⟨b, ⟨hb, hbc⟩, _⟩ := tiling.2 n.succ y (by positivity) hnR hy hyh
      have hne : a ≠ b := by
        intro he
        subst b
        exact (ne_of_lt hbc.2.1) haRight.symm
      have hab := row_separation tiling ha hb hne hac.2.2 hbc.2.2
      refine ⟨b, hb, hbc, n.succ, ?_⟩
      rcases hab with hab | hba
      · linarith [hbc.1]
      · have hc := hbc.2.1
        linarith [hac.1]

/-- Integer side lengths force integer left coordinates in an exact tiling. -/
private theorem exists_nat_left {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) (t : SquareTile) (ht : t ∈ tiles) :
    ∃ n : ℕ, t.left = n := by
  obtain ⟨hp, hx, hy, hxw, hyh⟩ := tiling.1 t ht
  have hpR : (0 : ℝ) < t.side := by exact_mod_cast hp
  have hxl : t.left < (w : ℝ) := by linarith
  have hyl : t.bottom < (h : ℝ) := by linarith
  let j := ⌊t.left⌋₊
  have hj : j < w := (Nat.floor_lt hx).2 hxl
  obtain ⟨a, ha, hac, k, hk⟩ := integral_cover_at_nat_x tiling hy hyl j hj
  have hl : (j : ℝ) ≤ t.left := Nat.floor_le hx
  have hu : t.left < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have haRight : j < k + a.side := by
    have hc := hac.2.1
    rw [hk, ← Nat.cast_add] at hc
    exact_mod_cast hc
  have hstep : (j : ℝ) + 1 ≤ ((k + a.side : ℕ) : ℝ) := by exact_mod_cast haRight
  have haCovers : a.covers t.left t.bottom := by
    refine ⟨hac.1.trans hl, ?_, hac.2.2⟩
    rw [hk, ← Nat.cast_add]
    exact hu.trans_le hstep
  obtain ⟨s, _, huniq⟩ := tiling.2 t.left t.bottom hx hxl hy hyl
  have htCovers : t.covers t.left t.bottom := ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  have hat : a = t := (huniq a ⟨ha, haCovers⟩).trans (huniq t ⟨ht, htCovers⟩).symm
  exact ⟨k, hat ▸ hk⟩

private def transposeTile : SquareTile ↪ SquareTile where
  toFun t := ⟨t.bottom, t.left, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hb, hl, hs⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨hl, hb, hs⟩

private theorem transpose_bounds {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) : SquareTiling w h (tiles.map transposeTile) := by
  have htCov (t : SquareTile) (x y : ℝ) : (transposeTile t).covers x y ↔ t.covers y x := by
    change (t.bottom ≤ x ∧ x < t.bottom + t.side ∧ t.left ≤ y ∧ y < t.left + t.side) ↔
      (t.left ≤ y ∧ y < t.left + t.side ∧ t.bottom ≤ x ∧ x < t.bottom + t.side)
    tauto
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hl, hb, hw, hh⟩ := tiling.1 s hs
    exact ⟨hp, hb, hl, hh, hw⟩
  · intro x y hx hX hy hY
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := tiling.2 y x hy hY hx hX
    refine ⟨transposeTile t, ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, (htCov t x y).2 hc⟩, ?_⟩
    rintro s ⟨hs, hsc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact congrArg transposeTile (huniq a ⟨ha, (htCov a x y).1 hsc⟩)

/-- Integer side lengths also force integer bottom coordinates. -/
private theorem exists_nat_bottom {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) (t : SquareTile) (ht : t ∈ tiles) :
    ∃ n : ℕ, t.bottom = n :=
  exists_nat_left (transpose_bounds tiling) (transposeTile t) (Finset.mem_map.mpr ⟨t, ht, rfl⟩)

private structure GridTile where
  x : ℕ
  y : ℕ
  size : ℕ
  deriving DecidableEq

private def realTile : GridTile ↪ SquareTile where
  toFun t := ⟨t.x, t.y, t.size⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hx, hy, hs⟩ := SquareTile.mk.inj h
    exact (GridTile.mk.injEq ..).mpr ⟨by exact_mod_cast hx, by exact_mod_cast hy, hs⟩

private def GridTile.covers (t : GridTile) (i j : ℕ) : Prop :=
  t.x ≤ i ∧ i < t.x + t.size ∧ t.y ≤ j ∧ j < t.y + t.size

private instance (t : GridTile) (i j : ℕ) : Decidable (t.covers i j) := by
  unfold GridTile.covers
  infer_instance

private theorem tile_of_grid {allow : ℕ → Prop} {h w : ℕ} (tiles : Finset GridTile)
    (positive : ∀ s, allow s → 0 < s)
    (hbound : ∀ t ∈ tiles, allow t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h)
    (hcover : ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j) :
    SquareTileable allow h w := by
  classical
  have cover_iff (t : GridTile) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (realTile t).covers x y ↔ t.covers ⌊x⌋₊ ⌊y⌋₊ := by
    change ((t.x : ℝ) ≤ x ∧ x < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ y ∧ y < (t.y : ℝ) + t.size) ↔ t.covers ⌊x⌋₊ ⌊y⌋₊
    simp only [GridTile.covers, ← Nat.cast_add,
      Nat.le_floor_iff hx, Nat.le_floor_iff hy, Nat.floor_lt hx, Nat.floor_lt hy]
  refine ⟨tiles.map realTile, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨ha₀, hx, hy⟩ := hbound a ha
    change 0 < a.size ∧ (0 : ℝ) ≤ a.x ∧ (0 : ℝ) ≤ a.y ∧
      (a.x : ℝ) + a.size ≤ w ∧ (a.y : ℝ) + a.size ≤ h
    exact ⟨positive a.size ha₀, by positivity, by positivity,
      by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro x y hx hxw hy hyh
    let i : Fin w := ⟨⌊x⌋₊, (Nat.floor_lt hx).2 hxw⟩
    let j : Fin h := ⟨⌊y⌋₊, (Nat.floor_lt hy).2 hyh⟩
    obtain ⟨s, hsc, huniq⟩ := hcover i j
    refine ⟨realTile s, ⟨Finset.mem_map.mpr ⟨s, s.property, rfl⟩, (cover_iff s x y hx hy).2 hsc⟩, ?_⟩
    rintro t ⟨ht, htc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact congrArg (fun tile : tiles => realTile tile) (huniq ⟨a, ha⟩ ((cover_iff a x y hx hy).1 htc))
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact (hbound a ha).1

private def CertifiedGrid (allow : ℕ → Prop) (h w : ℕ) (tiles : Finset GridTile) : Prop :=
  (∀ t ∈ tiles, allow t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h) ∧
    ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j

private theorem squareTileable_iff_certifiedGrid {allow : ℕ → Prop} {h w : ℕ}
    (positive : ∀ s, allow s → 0 < s) :
    SquareTileable allow h w ↔ ∃ tiles, CertifiedGrid allow h w tiles := by
  classical
  refine ⟨?_, fun ⟨tiles, hb, hc⟩ => tile_of_grid tiles positive hb hc⟩
  rintro ⟨S, hS, hallowS⟩
  have hintegral (t : S) : ∃ a : GridTile, realTile a = t.val := by
    obtain ⟨⟨l, b, s⟩, ht⟩ := t
    obtain ⟨x, hx⟩ := exists_nat_left hS ⟨l, b, s⟩ ht
    obtain ⟨y, hy⟩ := exists_nat_bottom hS ⟨l, b, s⟩ ht
    refine ⟨⟨x, y, s⟩, ?_⟩
    exact (SquareTile.mk.injEq ..).mpr ⟨hx.symm, hy.symm, rfl⟩
  choose ofReal hofReal using hintegral
  let cells := S.attach.image ofReal
  have hmem (a : GridTile) : a ∈ cells ↔ realTile a ∈ S := by
    constructor
    · intro ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hofReal b]
      exact b.property
    · intro ha
      refine Finset.mem_image.mpr ⟨⟨realTile a, ha⟩, by simp, ?_⟩
      exact realTile.injective (hofReal _)
  have aligns (t : GridTile) (x y : ℕ) : (realTile t).covers x y ↔ t.covers x y := by
    change ((t.x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < (t.y : ℝ) + t.size) ↔ t.covers x y
    simp only [GridTile.covers, ← Nat.cast_add, Nat.cast_le, Nat.cast_lt]
  refine ⟨cells, ?_, ?_⟩
  · intro a ha
    have hreal := (hmem a).1 ha
    obtain ⟨_, _, _, hx, hy⟩ := hS.1 (realTile a) hreal
    change (a.x : ℝ) + a.size ≤ w at hx
    change (a.y : ℝ) + a.size ≤ h at hy
    exact ⟨hallowS (realTile a) hreal, by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro i j
    obtain ⟨a, ⟨ha, hac⟩, hu⟩ := hS.2 i.val j.val (by positivity)
      (by exact_mod_cast i.isLt) (by positivity) (by exact_mod_cast j.isLt)
    let t := ofReal ⟨a, ha⟩
    have hreal : realTile t = a := hofReal ⟨a, ha⟩
    have htc : (realTile t).covers i.val j.val := hreal.symm ▸ hac
    have ht : t ∈ cells := (hmem t).2 (hreal.symm ▸ ha)
    refine ⟨⟨t, ht⟩, (aligns t i.val j.val).1 htc, ?_⟩
    intro b hb
    apply Subtype.ext
    apply realTile.injective
    change realTile b.val = realTile t
    rw [hreal]
    exact hu (realTile b.val) ⟨(hmem b.val).1 b.property, (aligns b.val i.val j.val).2 hb⟩

private def shiftRight (w : ℕ) : SquareTile ↪ SquareTile where
  toFun t := { t with left := t.left + w }
  inj' := by
    rintro ⟨l, b, s⟩ ⟨l', b', s'⟩ heq
    cases SquareTile.mk.inj heq with
    | intro hl hs =>
      obtain ⟨hb, hside⟩ := hs
      have he : l = l' := add_right_cancel hl
      exact SquareTile.mk.injEq .. |>.mpr ⟨he, hb, hside⟩

private theorem append_tiling {allow : ℕ → Prop} {h u v : ℕ}
    (hu : SquareTileable allow h u) (hv : SquareTileable allow h v) :
    SquareTileable allow h (u + v) := by
  classical
  obtain ⟨A, hA, hallowA⟩ := hu
  obtain ⟨B, hB, hallowB⟩ := hv
  let S := A ∪ B.map (shiftRight u)
  have memS (t : SquareTile) : t ∈ S ↔ t ∈ A ∨ ∃ b ∈ B, shiftRight u b = t := by
    simp [S]
  have shifted (b : SquareTile) (x y : ℝ) :
      (shiftRight u b).covers x y ↔ b.covers (x - u) y := by
    change
      (b.left + u ≤ x ∧ x < b.left + u + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side) ↔
        (b.left ≤ x - u ∧ x - u < b.left + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side)
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, h₃, h₄⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [memS] at ht
    obtain ht | ⟨b, hb, rfl⟩ := ht
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hA.1 t ht
      exact ⟨hs, hl, hf, hw.trans (by exact_mod_cast Nat.le_add_right u v), hh⟩
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hB.1 b hb
      change 0 < b.side ∧ 0 ≤ b.left + u ∧ 0 ≤ b.bottom ∧
        b.left + u + b.side ≤ ((u + v : ℕ) : ℝ) ∧ b.bottom + b.side ≤ h
      rw [Nat.cast_add]
      exact ⟨hs, by positivity, hf, by linarith, hh⟩
  · intro x y hx hxw hy hyh
    rw [Nat.cast_add] at hxw
    by_cases hxu : x < (u : ℝ)
    · obtain ⟨a, ⟨ha, hac⟩, hunique⟩ := hA.2 x y hx hxu hy hyh
      refine ⟨a, ⟨(memS a).2 (Or.inl ha), hac⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
      · exact hunique t ⟨ht, htc⟩
      · have hbLeft := (hB.1 b hb).2.1
        have hxLeft := ((shifted b x y).1 htc).1
        exfalso
        linarith
    · have hxu' : (u : ℝ) ≤ x := le_of_not_gt hxu
      obtain ⟨b, ⟨hb, hbc⟩, hunique⟩ :=
        hB.2 (x - u) y (by linarith) (by linarith) hy hyh
      refine ⟨shiftRight u b, ⟨(memS _).2 (Or.inr ⟨b, hb, rfl⟩),
        (shifted b x y).2 hbc⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b', hb', rfl⟩ := (memS t).1 ht
      · have hw := (hA.1 t ht).2.2.2.1
        have hxRight := htc.2.1
        exfalso
        linarith
      · exact congrArg (shiftRight u) (hunique b' ⟨hb', (shifted b' x y).1 htc⟩)
  · intro t ht
    obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
    · exact hallowA t ht
    · exact hallowB b hb

private theorem one_column {allow : ℕ → Prop} (k q : ℕ) (hk : 0 < k)
    (hallow : allow k) : SquareTileable allow (q * k) k := by
  classical
  let t (i : ℕ) : SquareTile := ⟨0, (i : ℝ) * k, k⟩
  let tiles := (Finset.range q).image t
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ht (a : SquareTile) : a ∈ tiles ↔ ∃ i : ℕ, i < q ∧ t i = a := by
    simp [tiles]
  refine ⟨tiles, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    have hiq : ((i : ℝ) + 1) ≤ q := by exact_mod_cast hi
    refine ⟨hk, by simp [t], by simp [t]; positivity, by simp [t], ?_⟩
    simpa [t, Nat.cast_mul, add_mul] using mul_le_mul_of_nonneg_right hiq hkR.le
  · intro x y hx hxk hy hyq
    rw [Nat.cast_mul] at hyq
    have hyScaled : 0 ≤ y / (k : ℝ) := div_nonneg hy hkR.le
    let i := ⌊y / (k : ℝ)⌋₊
    have hil : (i : ℝ) ≤ y / k := Nat.floor_le hyScaled
    have hir : y / (k : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hyLower : (i : ℝ) * k ≤ y := (le_div_iff₀ hkR).1 hil
    have hyUpper : y < ((i : ℝ) + 1) * k := (div_lt_iff₀ hkR).1 hir
    have hiq : i < q := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hyLower.trans_lt hyq) hkR.le)
    refine ⟨t i, ⟨(ht _).2 ⟨i, hiq, rfl⟩, ?_⟩, ?_⟩
    · have hyUpper' : y < (i : ℝ) * k + k := by simpa [add_mul] using hyUpper
      simpa [t, SquareTile.covers] using And.intro hx (And.intro hxk (And.intro hyLower hyUpper'))
    · rintro a ⟨ha, hac⟩
      obtain ⟨j, hj, rfl⟩ := (ht a).1 ha
      have hjLower : (j : ℝ) * k ≤ y := hac.2.2.1
      have hjUpper' : y < (j : ℝ) * k + k := hac.2.2.2
      have hjUpper : y < ((j : ℝ) + 1) * k := by simpa [add_mul] using hjUpper'
      have hji : j = i := by
        rcases lt_trichotomy j i with hjlt | heq | hjgt
        · have hs : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hjlt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
        · exact heq
        · have hs : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hjgt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
      rw [hji]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    exact hallow

private theorem empty_width (allow : ℕ → Prop) (h : ℕ) : SquareTileable allow h 0 := by
  refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
  intro x y hx hx0 _ _
  norm_num at hx0
  exact (not_lt_of_ge hx hx0).elim

private theorem repeat_columns {allow : ℕ → Prop} {h k : ℕ}
    (hcol : SquareTileable allow h k) (q : ℕ) : SquareTileable allow h (q * k) := by
  induction q with
  | zero => simpa using empty_width allow h
  | succ q ih => simpa [Nat.succ_mul] using append_tiling ih hcol

private theorem grid (k: ℕ) (hk : 0 < k) (hallow : allow235 k) (a b : ℕ) :
    SquareTileable allow235 (a * k) (b * k) :=
  repeat_columns (one_column k a hk hallow) b

private theorem unique_grid_cover {h w : ℕ} {tiles : Finset GridTile}
    (hcells : ∀ (i : Fin w) (j : Fin h), (tiles.filter (fun t => t.covers i j)).card = 1) :
    ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j := by
  intro i j
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hcells i j)
  have htmem : t ∈ tiles.filter (fun t => t.covers i j) := by
    rw [ht]
    simp
  obtain ⟨htile, hcover⟩ := Finset.mem_filter.mp htmem
  refine ⟨⟨t, htile⟩, hcover, ?_⟩
  intro s hs
  apply Subtype.ext
  have hsmem : s.val ∈ tiles.filter (fun t => t.covers i j) :=
    Finset.mem_filter.mpr ⟨s.property, hs⟩
  rw [ht] at hsmem
  exact Finset.mem_singleton.mp hsmem

private def nine_by_ten_tiles : Finset GridTile := {
  ⟨0, 4, 5⟩, ⟨5, 4, 5⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩, ⟨8, 0, 2⟩,
  ⟨0, 2, 2⟩, ⟨2, 2, 2⟩, ⟨4, 2, 2⟩, ⟨6, 2, 2⟩, ⟨8, 2, 2⟩ }

private def nine_by_fourteen_tiles : Finset GridTile := {
  ⟨0, 2, 7⟩, ⟨7, 2, 7⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩, ⟨8, 0, 2⟩,
  ⟨10, 0, 2⟩, ⟨12, 0, 2⟩ }

private theorem nine_by_ten : SquareTileable allow235 9 10 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid nine_by_ten_tiles (fun k h => ?_) (by decide) (unique_grid_cover ?_)
  · rcases h with h | h | h <;> omega
  · decide

private theorem nine_by_fourteen : SquareTileable allow2357 9 14 := by
  let (k : ℕ) : Decidable (allow2357 k) := by
    unfold allow2357 allow235
    infer_instance
  refine tile_of_grid nine_by_fourteen_tiles (fun k h => ?_) (by decide) (unique_grid_cover ?_)
  · rcases h with ((h | h | h) | h) <;> omega
  · decide

private theorem nine_width_construct_without_seven {n : ℕ} (hn : ∃ a b : ℕ, n = 3*a + 10*b) :
    SquareTileable allow235 9 n := by
  obtain ⟨a, b, rfl⟩ := hn
  have h₃ : SquareTileable allow235 9 3 :=
    one_column 3 3 (by decide) (Or.inr (Or.inl rfl))
  simpa [Nat.mul_comm] using
    append_tiling (repeat_columns h₃ a) (repeat_columns nine_by_ten b)

private theorem weaken_allow {h w : ℕ} (ht : SquareTileable allow235 h w) :
    SquareTileable allow2357 h w := by
  obtain ⟨tiles, htiles, hallow⟩ := ht
  exact ⟨tiles, htiles, fun t ht => Or.inl (hallow t ht)⟩

private theorem nine_width_construct_with_seven {n : ℕ} (hn : ∃ a b c : ℕ, n = 3*a + 10*b + 14*c) :
    SquareTileable allow2357 9 n := by
  obtain ⟨a, b, c, rfl⟩ := hn
  have h₁ : SquareTileable allow2357 9 (3*a + 10*b) :=
    weaken_allow (nine_width_construct_without_seven ⟨a, b, rfl⟩)
  simpa [Nat.mul_comm] using append_tiling h₁ (repeat_columns nine_by_fourteen c)

private theorem generated_without_seven {n a b : ℕ} (hn : n = 3 * a + 5 * b) (hb : b ≠ 1) :
    ∃ a' b' : ℕ, n = 3 * a' + 10 * b' := by
  by_cases he : b % 2 = 0
  · exact ⟨a, b / 2, by omega⟩
  · exact ⟨a + 5, (b - 3) / 2, by omega⟩

private theorem class_zero {n : ℕ} (hn : n % 3 = 0) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c :=
  ⟨n / 3, 0, 0, by omega⟩

private theorem class_one {n : ℕ} (hn : n % 3 = 1) (hmin : 10 ≤ n) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c :=
  ⟨(n - 10) / 3, 1, 0, by omega⟩

private theorem class_two {n : ℕ} (hn : n % 3 = 2) (hmin : 14 ≤ n) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c :=
  ⟨(n - 14) / 3, 0, 1, by omega⟩

private theorem generated_with_seven {n a b c : ℕ} (hn : n = 3 * a + 5 * b + 7 * c)
    (hbc : b + c ≠ 1) : ∃ a' b' c' : ℕ, n = 3 * a' + 10 * b' + 14 * c' := by
  by_cases h0 : n % 3 = 0
  · exact class_zero h0
  by_cases h1 : n % 3 = 1
  · apply class_one h1
    by_contra! hmin
    have hb : b ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases b <;> interval_cases c <;> omega
  apply class_two (by omega)
  by_contra! hmin
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> omega

private theorem vert_disjoint {n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow 9 n tiles) {a b : GridTile} (ha : a ∈ tiles)
    (hb : b ∈ tiles) (hne : a ≠ b) {x : ℕ}
    (hxa : a.x ≤ x ∧ x < a.x + a.size) (hxb : b.x ≤ x ∧ x < b.x + b.size) :
    a.y + a.size ≤ b.y ∨ b.y + b.size ≤ a.y := by
  by_contra! hoverlap
  obtain ⟨_, ax, ay⟩ := hgrid.1 a ha
  obtain ⟨_, _, by'⟩ := hgrid.1 b hb
  have apos : 0 < a.size := by omega
  have bpos : 0 < b.size := by omega
  let y := max a.y b.y
  have hya : y < a.y + a.size := max_lt (by omega) hoverlap.1
  have hyb : y < b.y + b.size := max_lt hoverlap.2 (by omega)
  let i : Fin n := ⟨x, hxa.2.trans_le ax⟩
  let j : Fin 9 := ⟨y, hya.trans_le ay⟩
  obtain ⟨_, _, huniq⟩ := hgrid.2 i j
  have hea := huniq ⟨a, ha⟩ ⟨hxa.1, hxa.2, le_max_left _ _, hya⟩
  have heb := huniq ⟨b, hb⟩ ⟨hxb.1, hxb.2, le_max_right _ _, hyb⟩
  exact hne (congrArg Subtype.val (hea.trans heb.symm))

private theorem large_starts_even {n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow 9 n tiles) (hmin : ∀ s, allow s → 2 ≤ s)
    {a : GridTile} (ha : a ∈ tiles) (hsize : a.size = 5 ∨ a.size = 7) :
    a.y % 2 = 0 := by
  obtain ⟨_, hright, htop⟩ := hgrid.1 a ha
  have hx : a.x < n := by omega
  let x : Fin n := ⟨a.x, hx⟩
  have hxa : a.x ≤ a.x ∧ a.x < a.x + a.size := ⟨le_rfl, by omega⟩
  by_contra! hn
  have hy : a.y = 1 ∨ a.y = 3 := by omega
  rcases hy with hy | hy
  · obtain ⟨b, hbCovers, _⟩ := hgrid.2 x ⟨0, by decide⟩
    obtain ⟨hbAllow, _, hbound⟩ := hgrid.1 b.val b.property
    have hbmin := hmin b.val.size hbAllow
    have hbX : b.val.x ≤ a.x ∧ a.x < b.val.x + b.val.size :=
      ⟨hbCovers.1, hbCovers.2.1⟩
    have hbY : b.val.y = 0 := Nat.eq_zero_of_le_zero hbCovers.2.2.1
    have hab : a ≠ b.val := by
      intro he
      rw [← he] at hbY
      omega
    have h := vert_disjoint hgrid ha b.property hab hxa hbX
    omega
  · have htop' : a.y + a.size = 8 := by omega
    let y : Fin 9 := ⟨8, by decide⟩
    obtain ⟨b, hbCovers, _⟩ := hgrid.2 x y
    obtain ⟨hbAllow, _, hbound⟩ := hgrid.1 b.val b.property
    have hbmin := hmin b.val.size hbAllow
    have hbX : b.val.x ≤ a.x ∧ a.x < b.val.x + b.val.size :=
      ⟨hbCovers.1, hbCovers.2.1⟩
    have hbY : 8 < b.val.y + b.val.size := hbCovers.2.2.2
    have hab : a ≠ b.val := by
      intro he
      rw [← he] at hbY
      omega
    have h := vert_disjoint hgrid ha b.property hab hxa hbX
    omega

private theorem large_projection_disjoint {n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow 9 n tiles)
    {a b : GridTile} (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    (hsizeA : 5 ≤ a.size) (hsizeB : 5 ≤ b.size) :
    Disjoint (Finset.Ico a.x (a.x + a.size)) (Finset.Ico b.x (b.x + b.size)) := by
  refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
  obtain ⟨_, _, ay⟩ := hgrid.1 a ha
  obtain ⟨_, _, by'⟩ := hgrid.1 b hb
  have h := vert_disjoint hgrid ha hb hne (Finset.mem_Ico.mp hxa) (Finset.mem_Ico.mp hxb)
  omega


private def cells (h w : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range w ×ˢ Finset.range h

private def tileCells (t : GridTile) : Finset (ℕ × ℕ) :=
  Finset.Ico t.x (t.x + t.size) ×ˢ Finset.Ico t.y (t.y + t.size)

private theorem mem_tileCells {t : GridTile} {p : ℕ × ℕ} :
    p ∈ tileCells t ↔ t.x ≤ p.1 ∧ p.1 < t.x + t.size ∧
      t.y ≤ p.2 ∧ p.2 < t.y + t.size := by
  rcases p with ⟨x, y⟩
  simp [tileCells, and_assoc]

private theorem sum_cells_as_tiles {h w : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (ht : CertifiedGrid allow h w tiles) (weight : ℕ × ℕ → ℤ) :
    ∑ q ∈ cells h w, weight q = ∑ t ∈ tiles, ∑ q ∈ tileCells t, weight q := by
  classical
  have inside {t : GridTile} (hm : t ∈ tiles) {p : ℕ × ℕ} (hp : p ∈ tileCells t) :
      p ∈ cells h w := by
    obtain ⟨_, hx, hy⟩ := ht.1 t hm
    have hp' := mem_tileCells.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hp'.2.1.trans_le hx), Finset.mem_range.mpr (hp'.2.2.2.trans_le hy)⟩
  have same : tiles.biUnion tileCells = cells h w := by
    ext p
    constructor
    · intro hp
      obtain ⟨t, ht, hp⟩ := Finset.mem_biUnion.mp hp
      exact inside ht hp
    · intro hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨t, hcover, _⟩ := ht.2 ⟨p.1, Finset.mem_range.mp hx⟩ ⟨p.2, Finset.mem_range.mp hy⟩
      exact Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hcover.1, hcover.2.1⟩, Finset.mem_Ico.mpr hcover.2.2⟩⟩
  have hdis : Set.PairwiseDisjoint (↑tiles) tileCells := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    have hc := Finset.mem_product.mp (inside ha hpa)
    obtain ⟨t, _, huniq⟩ := ht.2 ⟨p.1, Finset.mem_range.mp hc.1⟩ ⟨p.2, Finset.mem_range.mp hc.2⟩
    have h_a := huniq ⟨a, ha⟩ (mem_tileCells.mp hpa)
    have h_b := huniq ⟨b, hb⟩ (mem_tileCells.mp hpb)
    exact hab (congrArg Subtype.val (h_a.trans h_b.symm))
  rw [← same, Finset.sum_biUnion hdis]

private def sign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

private theorem sign_two (n : ℕ) : sign n + sign (n + 1) = 0 := by
  unfold sign
  split <;> split <;> omega

private theorem short_segment (n s : ℕ) (hs : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 7) :
    ∑ i ∈ Finset.Ico n (n+s), sign i = if s % 2 = 0 then 0 else sign n := by
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.Ico n (n + (k + 2)), sign i) =
        (∑ i ∈ Finset.Ico n (n + k), sign i) := by
    have h₁ : n + (k + 2) = n + (k + 1) + 1 := by omega
    have h₂ : n + (k + 1) = n + k + 1 := by omega
    rw [h₁, Finset.sum_Ico_succ_top (by omega), h₂, Finset.sum_Ico_succ_top (by omega)]
    have hs' := sign_two (n + k)
    omega
  have zero : (∑ i ∈ Finset.Ico n (n + 0), sign i) = 0 := by simp
  have one : (∑ i ∈ Finset.Ico n (n + 1), sign i) = sign n := by
    rw [Finset.sum_Ico_succ_top le_rfl]
    simp
  rcases hs with rfl | rfl | rfl | rfl
  · exact (hsum 0).trans zero
  · exact (hsum 1).trans one
  · exact (hsum 3).trans ((hsum 1).trans one)
  · exact (hsum 5).trans ((hsum 3).trans ((hsum 1).trans one))


private theorem row_weight (t : GridTile) (hs : t.size = 2 ∨ t.size = 3 ∨ t.size = 5 ∨ t.size = 7) :
    (∑ p ∈ tileCells t, sign p.2) =
      (t.size : ℤ) * (if t.size % 2 = 0 then 0 else sign t.y) := by
  rw [tileCells, Finset.sum_product]
  simp [short_segment t.y t.size hs, Nat.card_Ico]

private theorem column_weight (t : GridTile) (hs : t.size = 2 ∨ t.size = 3 ∨ t.size = 5 ∨ t.size = 7) :
    (∑ p ∈ tileCells t, sign p.1) =
      (t.size : ℤ) * (if t.size % 2 = 0 then 0 else sign t.x) := by
  rw [tileCells, Finset.sum_product_right]
  simp [short_segment t.x t.size hs, Nat.card_Ico]

private theorem total_row_weight (n : ℕ) : (∑ p ∈ cells 9 n, sign p.2) = n := by
  have yes : ∑ i ∈ Finset.range 9, sign i = 1 := by decide
  rw [cells, Finset.sum_product]
  simp [yes]

private theorem total_column_weight (n : ℕ) :
    (∑ p ∈ cells 9 n, sign p.1) = 9 * ∑ i ∈ Finset.range n, sign i := by
  rw [cells, Finset.sum_product_right]
  simp

private def legal (s : ℕ) : Prop := s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 7

private def large (tiles : Finset GridTile) : Finset GridTile :=
  tiles.filter (fun t => 5 ≤ t.size)

private theorem large_sum_le_width {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 9 n tiles) : (∑ t ∈ large tiles, t.size) ≤ n := by
  let lx (t : GridTile) := Finset.Ico t.x (t.x + t.size)
  have hd : Set.PairwiseDisjoint (↑(large tiles)) lx := by
    intro a ha b hb hab
    have h₁ := Finset.mem_filter.mp (show a ∈ large tiles from ha)
    have h₂ := Finset.mem_filter.mp (show b ∈ large tiles from hb)
    exact large_projection_disjoint ht h₁.1 h₂.1 hab h₁.2 h₂.2
  have hsub : (large tiles).biUnion lx ⊆ Finset.range n := by
    intro x hx
    obtain ⟨t, ht₁, htx⟩ := Finset.mem_biUnion.mp hx
    have hx₁ := (Finset.mem_Ico.mp htx).2
    exact Finset.mem_range.mpr (hx₁.trans_le (ht.1 t (Finset.mem_filter.mp ht₁).1).2.1)
  have hc := Finset.card_le_card hsub
  simpa [Finset.card_biUnion hd, lx, Nat.card_Ico] using hc

private def bySize (tiles : Finset GridTile) (s : ℕ) : Finset GridTile :=
  tiles.filter (fun t => t.size = s)

private theorem large_sum_counts {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 9 n tiles) :
    (∑ t ∈ large tiles, t.size) = 5 * (bySize tiles 5).card + 7 * (bySize tiles 7).card := by
  have hs : ∑ t ∈ large tiles, t.size =
      ∑ t ∈ tiles, ((if t.size = 5 then 5 else 0) + (if t.size = 7 then 7 else 0)) := by
    rw [large, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t hmem
    have h := (ht.1 t hmem).1
    unfold legal at h
    rcases h with h | h | h | h <;> simp [h]
  rw [hs, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp [bySize, Nat.mul_comm]

private theorem row_divisible {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 9 n tiles) :
    (3 : ℤ) ∣ (n : ℤ) - (∑ t ∈ large tiles, (t.size : ℤ)) := by
  have hm : ∀ s, legal s → 2 ≤ s := by
    rintro s (h | h | h | h) <;> omega
  have hstep (t : GridTile) (hmem : t ∈ tiles) :
      (3 : ℤ) ∣ (∑ p ∈ tileCells t, sign p.2) - (if 5 ≤ t.size then (t.size : ℤ) else 0) := by
    have hs := (ht.1 t hmem).1
    rw [row_weight t hs]
    rcases hs with h | h | h | h
    · simp [h]
    · simp [h]
    · have he := large_starts_even ht hm hmem (Or.inl h)
      simp [h, sign, he]
    · have he := large_starts_even ht hm hmem (Or.inr h)
      simp [h, sign, he]
  have hsum := Finset.dvd_sum hstep
  rw [Finset.sum_sub_distrib, ← sum_cells_as_tiles ht, total_row_weight, ← Finset.sum_filter] at hsum
  exact hsum

private theorem large_card_counts {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 9 n tiles) :
    (large tiles).card = (bySize tiles 5).card + (bySize tiles 7).card := by
  have hu : large tiles = bySize tiles 5 ∪ bySize tiles 7 := by
    ext t
    simp only [large, bySize, Finset.mem_filter, Finset.mem_union]
    by_cases hm : t ∈ tiles
    · have hs := (ht.1 t hm).1
      unfold legal at hs
      rcases hs with h | h | h | h <;> simp [hm, h]
    · simp [hm]
  have hd : Disjoint (bySize tiles 5) (bySize tiles 7) := by
    refine Finset.disjoint_left.mpr fun q h₅ h₇ => ?_
    have h₅' := (Finset.mem_filter.mp h₅).2
    have h₇' := (Finset.mem_filter.mp h₇).2
    omega
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem not_one_large {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 9 n tiles) :
    (large tiles).card ≠ 1 := by
  classical
  intro hc
  obtain ⟨t, htone⟩ := Finset.card_eq_one.mp hc
  have hlarge : t ∈ large tiles := by rw [htone]; simp
  obtain ⟨htmem, htSize⟩ := Finset.mem_filter.mp hlarge
  have hweight : (3 : ℤ) ∣ ∑ t ∈ tiles, ∑ p ∈ tileCells t, sign p.1 := by
    rw [← sum_cells_as_tiles ht, total_column_weight]
    exact ⟨3 * ∑ i ∈ Finset.range n, sign i, by ring⟩
  have hsmall : (3 : ℤ) ∣ ∑ u ∈ tiles.erase t, ∑ p ∈ tileCells u, sign p.1 := by
    apply Finset.dvd_sum
    intro u hu
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
    have hnot : ¬5 ≤ u.size := by
      intro huSize
      have h : u ∈ large tiles := Finset.mem_filter.mpr ⟨hu, huSize⟩
      rw [htone] at h
      exact hne (Finset.mem_singleton.mp h)
    have hlegal := (ht.1 u hu).1
    rw [column_weight u hlegal]
    have hfine : u.size = 2 ∨ u.size = 3 := by
      unfold legal at hlegal
      omega
    rcases hfine with hs | hs <;> simp [hs]
  have hdecomp := Finset.sum_erase_add (f := fun u => ∑ p ∈ tileCells u, sign p.1) tiles htmem
  have hdifference := dvd_sub hweight hsmall
  rw [← hdecomp, add_sub_cancel_left] at hdifference
  have hlegal := (ht.1 t htmem).1
  rw [column_weight t hlegal] at hdifference
  have hsz : t.size = 5 ∨ t.size = 7 := by
    unfold legal at hlegal
    omega
  rcases hsz with h₅ | h₇
  · by_cases hx : t.x % 2 = 0 <;> norm_num [h₅, sign, hx] at hdifference
  · by_cases hx : t.x % 2 = 0 <;> norm_num [h₇, sign, hx] at hdifference

private theorem tile_width_formula {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 9 n tiles) :
    ∃ a : ℕ, n = 3 * a + 5 * (bySize tiles 5).card + 7 * (bySize tiles 7).card := by
  have hb := large_sum_le_width ht
  rw [large_sum_counts ht] at hb
  have hd := row_divisible ht
  have hc : (∑ t ∈ large tiles, (t.size : ℤ)) =
      5 * ((bySize tiles 5).card : ℤ) + 7 * ((bySize tiles 7).card : ℤ) := by
    exact_mod_cast large_sum_counts ht
  rw [hc] at hd
  obtain ⟨a, ha⟩ := hd
  have hsign : 0 ≤ a := by omega
  refine ⟨a.toNat, ?_⟩
  have he : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hsign
  omega

private theorem certified_widen {allow : ℕ → Prop} {n : ℕ} {tiles : Finset GridTile}
    (h : CertifiedGrid allow 9 n tiles) (hl : ∀ s, allow s → legal s) :
    CertifiedGrid legal 9 n tiles := by
  refine ⟨?_, h.2⟩
  intro t hm
  obtain ⟨hs, hx, hy⟩ := h.1 t hm
  exact ⟨hl t.size hs, hx, hy⟩

private theorem needs_width_without_seven {n : ℕ} (h : SquareTileable allow235 9 n) :
    ∃ a b : ℕ, n = 3 * a + 10 * b := by
  have hp : ∀ s, allow235 s → 0 < s := by
    intro s hs
    rcases hs with he | he | he <;> omega
  obtain ⟨tiles, ht⟩ := (squareTileable_iff_certifiedGrid hp).mp h
  have ht' : CertifiedGrid legal 9 n tiles :=
    certified_widen ht (fun _ h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
  have h7 : (bySize tiles 7).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t hmem
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hs, _, _⟩ := ht.1 t hm
    rcases hs with hs | hs | hs <;> omega
  obtain ⟨a, ha⟩ := tile_width_formula ht'
  have hc := large_card_counts ht'
  rw [h7, add_zero] at hc
  have hnot : (bySize tiles 5).card ≠ 1 := by
    rw [← hc]
    exact not_one_large ht'
  rw [h7, Nat.mul_zero, add_zero] at ha
  exact generated_without_seven ha hnot

private theorem needs_width_with_seven {n : ℕ} (h : SquareTileable allow2357 9 n) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c := by
  have hp : ∀ s, allow2357 s → 0 < s := by
    intro s hs
    rcases hs with ((he | he | he) | he) <;> omega
  obtain ⟨tiles, ht⟩ := (squareTileable_iff_certifiedGrid hp).mp h
  have ht' : CertifiedGrid legal 9 n tiles :=
    certified_widen ht (fun _ h => by
      rcases h with ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  obtain ⟨a, ha⟩ := tile_width_formula ht'
  have hnot : (bySize tiles 5).card + (bySize tiles 7).card ≠ 1 := by
    rw [← large_card_counts ht']
    exact not_one_large ht'
  exact generated_with_seven ha hnot

theorem wishpool_solution : wishpool_target_prop :=
  ⟨fun _ => ⟨needs_width_without_seven, nine_width_construct_without_seven⟩,
    fun _ => ⟨needs_width_with_seven, nine_width_construct_with_seven⟩⟩
