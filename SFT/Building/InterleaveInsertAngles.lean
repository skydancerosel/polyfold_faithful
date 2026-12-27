import SFT.Building.InterleaveInsertBuilding

/-!
# Insertion of trivial cylinders, 3: the angles

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

The angles at the new interface pairs are chosen such that they match, and such that the composed angle of a chain between two punctures of `y_c` is the angle of `y_c`. In coordinates an angle is given by a constant `≠ 0`. On each strand there are cumulative constants `κ_i`; the angle between the floors `i` and
`i + 1` has the constant `κ_{i+1} / κ_i`. They are `1` at the beginning, constant on the cylinders, and at the end `κ` is the constant of the angle of `y_c`.

* `NodedSurface.Fits.transfer`: ends with the same parametrization have the same matching constants.
* `Pattern.exists_low_end`, `Pattern.exists_upp_end`: the ends of the map at the punctures.
* **`Pattern.Consts`**, **`Pattern.exists_consts`**: the constants exist.
* **`Pattern.Consts.good`**: the angles match.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface CylEnd BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **Ends with the same parametrization have the same matching constants.** -/
theorem NodedSurface.Fits.transfer {X : NodedSurface} {k : ℕ} {d ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {x y y' : X.S} {φ χ χ' : OpenPartialHomeomorph X.S ℂ} {c c' : ℝ} {γ : EmbeddedLoop E Q} (hε : IsEndSign ε) (hk : 3 ≤ k)
    (hd : d < 2 * Real.pi) (hχ : X.IsHolChart χ y) (hχ' : X.IsHolChart χ' y') (h : X.EndRep k d ε P a u χ c γ) (h' : X.EndRep k d ε P a u χ' c' γ) {e : ℂ} (he : e ≠ 0) (hf : X.Fits u φ χ x y e) : X.Fits u φ χ' x y' e := by
  rintro ⟨v, w'⟩ ⟨r, hr, h1⟩
  simp only at h1
  obtain ⟨w, hw⟩ := hχ.dφ_surjective (X.dφ χ' y' w')
  have hw' : w' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') he h1.symm
  obtain ⟨q, h2, h3⟩ := hf (v, w) ⟨r, hr, by simp only [hw]; exact h1⟩
  obtain ⟨ρ, hρ, θ, hθ⟩ := hχ'.exists_dir hw'
  exact ⟨q, h2, (h'.isDirLimit_iff hε hk hd hχ' hρ hθ).2 ((h.isDirLimit_iff hε hk hd hχ hρ (hw.trans hθ)).1 h3)⟩

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {K S : Type} [Finite K] [Finite S]

namespace Pattern

variable {y : K → Building H k δ} (T : Pattern y S)

/-- The map to `Q`. It does not depend on the angles. -/
abbrev mapU : T.dom.S → Q := (T.data fun _ _ _ _ => ∅).u

/-- The function to `ℝ`. -/
abbrev mapA : T.dom.S → ℝ := (T.data fun _ _ _ _ => ∅).a

variable {T} (hδ : ∀ o, 0 < δ o)
include hδ

theorem exists_low_end {s : T.Str} {i : ℕ} {x : T.dom.S} (h : T.Low s i x) :
    ∃ φ c, ∃ γ ∈ (T.orb s).1.reps, T.dom.IsHolChart φ x ∧ T.dom.EndRep k (δ (some (T.orb s))) 1 (T.orb s).1 T.mapA T.mapU φ c γ := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, rfl, rfl, rfl⟩
  · obtain ⟨φ, φ', h1, h2⟩ := (T.isEmb_cp ⟨(s, i), h⟩).exists_cylEnds (P := T.orb s) (a := T.mapA) (u := T.mapU) (fun _ => rfl) fun _ => rfl
    exact ⟨φ, 0, _, par_mem _, h1.pos, (h2 k (hδ _).le).1⟩
  · obtain ⟨φ, hφ, b, γ, hγ, r⟩ := Building.exists_endRep hδ (y c) (Or.inl rfl) ((y c).isBuilding.end_pos z.1 z.2 _ (T.orb_pos c z))
    obtain ⟨ψ, h1, h2⟩ := (T.isEmb_pt c).exists_push_endRep (a := T.mapA) (u := T.mapU) (fun _ => rfl) (fun _ => rfl) hφ r
    exact ⟨ψ, b, γ, hγ, h1, h2⟩

theorem exists_upp_end {s : T.Str} {i : ℕ} {x : T.dom.S} (h : T.Upp s i x) :
    ∃ φ c, ∃ γ ∈ (T.orb s).1.reps, T.dom.IsHolChart φ x ∧ T.dom.EndRep k (δ (some (T.orb s))) (-1) (T.orb s).1 T.mapA T.mapU φ c γ := by
  have ho := h.orbit_eq (A := fun _ _ _ _ => ∅)
  rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
  · obtain ⟨φ, hφ, b, γ, hγ, r⟩ := Building.exists_endRep hδ (y c) (Or.inr rfl) ((y c).isBuilding.end_neg w (T.upp_pt.1 ⟨_, _, h⟩) _ ho)
    obtain ⟨ψ, h1, h2⟩ := (T.isEmb_pt c).exists_push_endRep (a := T.mapA) (u := T.mapU) (fun _ => rfl) (fun _ => rfl) hφ r
    exact ⟨ψ, b, γ, hγ, h1, h2⟩
  · obtain rfl := T.upp_cp.1 ⟨_, _, h⟩
    obtain rfl : s = p.1.1 := h.strand (Or.inl ⟨p.2, rfl⟩)
    obtain ⟨φ, φ', h1, h2⟩ := (T.isEmb_cp p).exists_cylEnds (P := T.orb p.1.1) (a := T.mapA) (u := T.mapU) (fun _ => rfl) fun _ => rfl
    exact ⟨φ', 0, _, par_mem _, h1.neg, (h2 k (hδ _).le).2⟩

omit hδ

variable (T) in
/-- **Coordinates and cumulative constants**: `ch` is a coordinate at every point, on the inserted cylinders the standard one; `κ_{i+1} / κ_i` matches between the floors `i` and `i + 1`, and `κ` ends with the constant of the angle of `y_c`. -/
structure Consts (ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ) (κ : T.Str → ℕ → ℂ) : Prop where
  chart : ∀ x, T.dom.IsHolChart (ch x) x
  cyl : ∀ p : T.Cyl, T.dom.IsCylCoord (T.cp p p0) (T.cp p pI) (ch (T.cp p p0)) (ch (T.cp p pI))
  ne : ∀ s i, κ s i ≠ 0
  fits : ∀ s i x x', T.Low s i x → T.Upp s (i + 1) x' → T.dom.Fits T.mapU (ch x) (ch x') x x' (κ s (i + 1) / κ s i)
  start : ∀ c z, κ (.inl ⟨c, z⟩) (T.f c ((y c).data.floor z.1)) = 1
  angle : ∀ c z q, (y c).data.IsIface z.1 q → (y c).data.angle z.1 q = T.dom.raySet (ch (T.pt c z.1)) (ch (T.pt c q)) (T.pt c z.1) (T.pt c q) (κ (.inl ⟨c, z⟩) (T.f c ((y c).data.floor q)))

theorem map_tm_pt (c : K) (z q : (y c).dom.S) (A : Set (E2 × E2)) : Prod.map (tm (y c).dom T.dom (T.pt c) z) (tm (y c).dom T.dom (T.pt c) q) ⁻¹' A = A := by
  rw [T.tm_pt, T.tm_pt]; rfl

variable (T) in
include hδ in
/-- **Coordinates and constants exist.** -/
theorem exists_consts (hk : 3 ≤ k) (hδ' : ∀ o, δ o < 2 * Real.pi) : ∃ ch κ, T.Consts ch κ := by
  classical
  -- the coordinates
  have h0 : ∀ p : T.Cyl, ∃ φ φ', T.dom.IsCylCoord (T.cp p p0) (T.cp p pI) φ φ' ∧ T.dom.EndRep k (δ (some (T.orb p.1.1))) 1 (T.orb p.1.1).1 T.mapA T.mapU φ 0 (par (T.orb p.1.1)) ∧
      T.dom.EndRep k (δ (some (T.orb p.1.1))) (-1) (T.orb p.1.1).1 T.mapA T.mapU φ' 0 (par (T.orb p.1.1)) := fun p => by
    obtain ⟨φ, φ', h1, h2⟩ := (T.isEmb_cp p).exists_cylEnds (P := T.orb p.1.1) (a := T.mapA) (u := T.mapU) (fun _ => rfl) fun _ => rfl
    exact ⟨φ, φ', h1, h2 k (hδ _).le⟩
  choose φ φ' h1 h2 h3 using h0
  obtain ⟨ch, hch, hp, hn⟩ : ∃ ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ, (∀ x, T.dom.IsHolChart (ch x) x) ∧ (∀ p, ch (T.cp p p0) = φ p) ∧ ∀ p, ch (T.cp p pI) = φ' p := by
    have h4 : ∀ x : T.dom.S, ∃ ψ, T.dom.IsHolChart ψ x ∧ (∀ p, x = T.cp p p0 → ψ = φ p) ∧ ∀ p, x = T.cp p pI → ψ = φ' p := fun x => by
      rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
      · obtain ⟨ψ, h⟩ := T.dom.exists_isHolChart (T.pt c w)
        exact ⟨ψ, h, fun p e => (T.pt_ne_cp e).elim, fun p e => (T.pt_ne_cp e).elim⟩
      · by_cases e0 : w = p0
        · subst e0
          refine ⟨φ p, (h1 p).pos, fun p' e => ?_, fun p' e => ?_⟩ <;> obtain rfl := T.cp_fst e
          · rfl
          · exact (p0_ne_pI (T.cp_inj e)).elim
        by_cases e1 : w = pI
        · subst e1
          refine ⟨φ' p, (h1 p).neg, fun p' e => ?_, fun p' e => ?_⟩ <;> obtain rfl := T.cp_fst e
          · exact (p0_ne_pI (T.cp_inj e).symm).elim
          · rfl
        · obtain ⟨ψ, h⟩ := T.dom.exists_isHolChart (T.cp p w)
          refine ⟨ψ, h, fun p' e => ?_, fun p' e => ?_⟩ <;> obtain rfl := T.cp_fst e
          · exact (e0 (T.cp_inj e)).elim
          · exact (e1 (T.cp_inj e)).elim
    choose ch a1 a2 a3 using h4
    exact ⟨ch, a1, fun p => a2 _ p rfl, fun p => a3 _ p rfl⟩
  have hq : ∀ p : T.Cyl, T.Low p.1.1 p.1.2 (T.cp p p0) := fun p => Or.inl ⟨p.2, rfl⟩
  have hq' : ∀ p : T.Cyl, T.Upp p.1.1 p.1.2 (T.cp p pI) := fun p => Or.inl ⟨p.2, rfl⟩
  -- a matching constant for a positive and a negative puncture of one strand
  have ex : ∀ {s i i'} {x x' : T.dom.S}, T.Low s i x → T.Upp s i' x' → ∃ e : ℂ, e ≠ 0 ∧ T.dom.Fits T.mapU (ch x) (ch x') x x' e := fun {s i i' x x'} hx hx' => by
    obtain ⟨ψ, b, γ, hγ, hψ, r⟩ := exists_low_end hδ hx
    obtain ⟨ψ', b', γ', hγ', hψ', r'⟩ := exists_upp_end hδ hx'
    exact r.exists_fits hk (hδ' _) (hδ' _) hψ hψ' hγ hγ' r' (hch x) (hch x')
  -- the first constant of a strand
  have he : ∀ s : T.Str, ∃ e : ℂ, e ≠ 0 ∧ (match s with
      | .inl z => ∀ i h, T.dom.Fits T.mapU (ch (T.pt z.1 z.2.1)) (ch (T.cp ⟨(.inl z, i), h⟩ pI)) (T.pt z.1 z.2.1) (T.cp ⟨(.inl z, i), h⟩ pI) e
      | .inr _ => e = 1) := fun s => by
    match s with
    | .inr _ => exact ⟨1, one_ne_zero, rfl⟩
    | .inl ⟨c, z⟩ =>
      by_cases h : ∃ i, T.lo (.inl ⟨c, z⟩) ≤ i ∧ i < T.hi (.inl ⟨c, z⟩)
      · obtain ⟨i₀, h₀⟩ := h
        obtain ⟨e, e0, e1⟩ := ex (Or.inr ⟨c, z, rfl, rfl, rfl⟩) (hq' ⟨(.inl ⟨c, z⟩, i₀), h₀⟩)
        refine ⟨e, e0, fun i h => ?_⟩
        have r := h3 ⟨(.inl ⟨c, z⟩, i₀), h₀⟩
        have r' := h3 ⟨(.inl ⟨c, z⟩, i), h⟩
        rw [← hn] at r r'
        exact e1.transfer (Or.inr rfl) hk (hδ' _) (hch _) (hch _) r r' e0
      · exact ⟨1, one_ne_zero, fun i hi => (h ⟨i, hi⟩).elim⟩
  -- the last constant of a strand
  have ht : ∀ s : T.Str, ∃ t : ℂ, t ≠ 0 ∧ (match s with
      | .inl z => ∀ q, (y z.1).data.IsIface z.2.1 q → (y z.1).data.angle z.2.1 q = T.dom.raySet (ch (T.pt z.1 z.2.1)) (ch (T.pt z.1 q)) (T.pt z.1 z.2.1) (T.pt z.1 q) t
      | .inr (.inl q) => ∀ i h, i + 1 = T.f q.1 0 → T.dom.Fits T.mapU (ch (T.cp ⟨(.inr (.inl q), i), h⟩ p0)) (ch (T.pt q.1 q.2.1)) (T.cp ⟨(.inr (.inl q), i), h⟩ p0) (T.pt q.1 q.2.1) t
      | .inr (.inr _) => True) := fun s => by
    match s with
    | .inr (.inr _) => exact ⟨1, one_ne_zero, trivial⟩
    | .inr (.inl ⟨c, q⟩) =>
      by_cases h : ∃ i, (T.lo (.inr (.inl ⟨c, q⟩)) ≤ i ∧ i < T.hi (.inr (.inl ⟨c, q⟩))) ∧ i + 1 = T.f c 0
      · obtain ⟨i₀, h₀, e₀⟩ := h
        obtain ⟨e, e0, e1⟩ := ex (hq ⟨(.inr (.inl ⟨c, q⟩), i₀), h₀⟩) (Or.inr (Or.inr ⟨c, q, rfl, rfl, rfl⟩))
        refine ⟨e, e0, fun i h hi => ?_⟩
        obtain rfl : i = i₀ := by simp only at hi; omega
        exact e1
      · exact ⟨1, one_ne_zero, fun i hi h' => (h ⟨i, hi, h'⟩).elim⟩
    | .inl ⟨c, z⟩ =>
      by_cases h : ∃ q, (y c).data.IsIface z.1 q
      · obtain ⟨q, hzq⟩ := h
        have a1 := (y c).isBuilding.angle_iface _ _ hzq
        rw [← map_tm_pt (T := T) c z.1 q ((y c).data.angle z.1 q), (T.isEmb_pt c).isAngle_iff] at a1
        obtain ⟨t, t0, e⟩ := (isAngle_iff_chart (hch _) (hch _)).1 a1
        refine ⟨t, t0, fun q' hq' => ?_⟩
        obtain rfl := eq_of_nodes hzq.1 hq'.1
        exact e
      · exact ⟨1, one_ne_zero, fun q hq => (h ⟨q, hq⟩).elim⟩
  choose e e0 e1 using he
  choose t t0 t1 using ht
  let κ : T.Str → ℕ → ℂ := fun s i => if T.hi s ≤ i then t s else if T.lo s ≤ i then e s else 1
  have k1 : ∀ {s i}, T.hi s ≤ i → κ s i = t s := fun h => if_pos h
  have k2 : ∀ {s i}, T.lo s ≤ i ∧ i < T.hi s → κ s i = e s := fun h => (if_neg (not_le.2 h.2)).trans (if_pos h.1)
  have k3 : ∀ {s i}, i < T.lo s → i < T.hi s → κ s i = 1 := fun h h' => (if_neg (not_le.2 h')).trans (if_neg (not_le.2 h))
  have ks : ∀ c z, κ (.inl ⟨c, z⟩) (T.f c ((y c).data.floor z.1)) = 1 := fun c z => k3 (Nat.lt_succ_self _) (T.f_lt_F ((y c).isBuilding.floor_le _))
  refine ⟨ch, κ, hch, fun p => by rw [hp, hn]; exact h1 p, fun s i => ?_, fun s i x x' hx hx' => ?_, ks, fun c z q h => ?_⟩
  · change (if _ then _ else if _ then _ else _) ≠ _
    split_ifs
    exacts [t0 s, e0 s, one_ne_zero]
  · -- limits are unique
    have un : ∀ {s i} {x : T.dom.S}, T.Low s i x → ∀ v : E2, v ≠ 0 → ∀ q q', T.dom.IsDirLimit T.mapU x v q → T.dom.IsDirLimit T.mapU x v q' → q = q' := fun {s i x} hx v hv q q' => by
      obtain ⟨ψ, b, γ, hγ, hψ, r⟩ := exists_low_end hδ hx
      exact r.dirLimit_unique (Or.inl rfl) hk (hδ' _) hψ hv
    have un' : ∀ {s i} {x : T.dom.S}, T.Upp s i x → ∀ v : E2, v ≠ 0 → ∀ q q', T.dom.IsDirLimit T.mapU x v q → T.dom.IsDirLimit T.mapU x v q' → q = q' := fun {s i x} hx v hv q q' => by
      obtain ⟨ψ, b, γ, hγ, hψ, r⟩ := exists_upp_end hδ hx
      exact r.dirLimit_unique (Or.inr rfl) hk (hδ' _) hψ hv
    -- two cylinders of one strand
    have cc : ∀ s i j h h', T.dom.Fits T.mapU (ch (T.cp ⟨(s, i), h⟩ p0)) (ch (T.cp ⟨(s, j), h'⟩ pI)) (T.cp ⟨(s, i), h⟩ p0) (T.cp ⟨(s, j), h'⟩ pI) 1 := fun s i j h h' => by
      have r := h2 ⟨(s, i), h⟩
      have r' := h3 ⟨(s, j), h'⟩
      rw [← hp] at r
      rw [← hn] at r'
      exact r.fits_one hk (hδ' _) (hδ' _) (hch _) (hch _) r'
    -- the angle of `y_c`
    have yy : ∀ c (z : (y c).data.posAll) q, (y c).data.IsIface z.1 q → T.dom.Fits T.mapU (ch (T.pt c z.1)) (ch (T.pt c q)) (T.pt c z.1) (T.pt c q) (t (.inl ⟨c, z⟩)) := fun c z q h v hv => by
      rw [← t1 (.inl ⟨c, z⟩) q h] at hv
      obtain ⟨w, a1, a2⟩ := (y c).isBuilding.angle_match _ _ v hv
      have b1 := ((T.isEmb_pt c).isDirLimit_iff (u := T.mapU)).1 a1
      have b2 := ((T.isEmb_pt c).isDirLimit_iff (u := T.mapU)).1 a2
      rw [T.tm_pt] at b1 b2
      exact ⟨w, b1, b2⟩
    rcases hx with ⟨h, rfl⟩ | ⟨c, z, rfl, rfl, rfl⟩ <;> rcases hx' with ⟨h', rfl⟩ | ⟨c', z', q, hq, es, ei, rfl⟩ | ⟨c', q, es, ei, rfl⟩
    · rw [k2 h, k2 h', div_self (e0 s)]; exact cc _ _ _ _ _
    · subst es
      rw [k2 h, k1 (by rw [hi_of_iface hq, ei])]
      exact Fits.solve (hch _) (hch (T.cp ⟨(_, i), h⟩ pI)) (e0 _) (t0 _) (un (Or.inr ⟨c', z', rfl, rfl, rfl⟩)) (un' (hq' ⟨(_, i), h⟩)) (e1 (.inl ⟨c', z'⟩) i h) (cc _ _ _ _ _) (yy c' z' q hq)
    · subst es
      rw [k2 h, k1 (show T.f c' 0 ≤ i + 1 from ei.ge), show e (.inr (.inl ⟨c', q⟩)) = 1 from e1 (.inr (.inl ⟨c', q⟩)), div_one]
      exact t1 (.inr (.inl ⟨c', q⟩)) i h ei
    · rw [ks, k2 h', div_one]; exact e1 (.inl ⟨c, z⟩) _ h'
    · cases es
      rw [ks, k1 (by rw [hi_of_iface hq, ei]), div_one]
      exact yy c z q hq
    · cases es
  · rw [k1 (hi_of_iface h).le]
    exact t1 (.inl ⟨c, z⟩) q h

variable {ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ} {κ : T.Str → ℕ → ℂ}

variable (T) in
/-- The angles with the constants `κ_{i+1} / κ_i`. -/
def angles (ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ) (κ : T.Str → ℕ → ℂ) (s : T.Str) (i : ℕ) (x x' : T.Pt) : Set (E2 × E2) := T.dom.raySet (ch x) (ch x') x x' (κ s (i + 1) / κ s i)

/-- **They match.** -/
theorem Consts.good (h : T.Consts ch κ) : T.GoodAngles (T.angles ch κ) := fun s i x x' h1 h2 =>
  ⟨(isAngle_iff_chart (h.chart x) (h.chart x')).2 ⟨_, div_ne_zero (h.ne _ _) (h.ne _ _), rfl⟩, h.fits s i x x' h1 h2⟩

end Pattern

end SFT
