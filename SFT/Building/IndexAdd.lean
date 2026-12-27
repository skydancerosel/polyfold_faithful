import SFT.Building.IndexAddSum
import SFT.Building.CylRegularConst
import SFT.Building.FacesEuler

/-!
# Additivity of the index and of the Chern number

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1. For a map
`(a, u) : S → ℝ × Q` with ends over periodic orbits and a partition of `S` into open and closed parts which respects the nodal pairs, the linearized operator with asymptotic constants is the direct
sum of the operators of the restrictions of the map.

* `IsSmoothCylMap.restr`, `PunctData.restr`, `OrbitData.restr`: the restrictions.
* **`Partition.index_map`**: the index of the operator is the sum of the indices of the restrictions, for all choices at the punctures.
* **`Partition.c1_add`**: `c₁` is additive; **`Partition.c1_add'`**: `Σ ε_x μ(P_x) + 2 c₁` is additive, for independent choices of the trivializations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. Sections which vanish at the ends -/

/-- Smooth sections which vanish near the points of the system are of every level. -/
theorem mem_secs_of_zero {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {r : X.S → F}
    (h1 : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ r y) (h2 : ∀ y ∉ W.pts, B.P y (r y) = r y) (h3 : ∀ y ∈ W.pts, ∀ᶠ z in 𝓝 y, r z = 0)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) : r ∈ B.secs ℓ hℓ m := by
  have c1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => r (X.polar φ p)) (r x) := fun x hx => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds (h3 x hx))
    refine ⟨φ, hφ, (EndSystem.EndBundle.end_zero (k := ℓ + m) (W.w_pos m x).le).congr (s₁ := s) fun p hp => ?_⟩
    have h4 : r (X.polar φ p) = 0 := (hs p hp).2
    change 0 = r (X.polar φ p) - r x
    rw [h4, (h3 x hx).self_of_nhds, sub_zero]
  have c2 : ∀ x ∉ W.pts, SobInvHloc (ℓ + m) r x := fun x hx => hloc_of_contMDiff _ ((EndSystem.eventually_notMem hx).mono fun z hz => h1 z hz)
  exact ⟨EndSystem.mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ c1 c2, fun x hx => (h3 x (Or.inl hx)).self_of_nhds, fun x y hxy => by
    rw [(h3 x (Or.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩)).self_of_nhds, (h3 y (Or.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩)).self_of_nhds], c1, c2⟩, h2⟩

/-! ## 2. The restriction of the map -/

section Restr

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {U : Opens X.S} {hU : IsClosed (U : Set X.S)}

theorem CylEndAt.restr {J : Q → ℝ × E →L[ℝ] ℝ × E} {x : (X.part U hU).S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q} (h : CylEndAt W J a u (pval hU x) φ A c q) :
    CylEndAt (W.restr U hU) J (fun y => a (pval hU y)) (fun y => u (pval hU y)) x (down hU φ x) A c q where
  hol := isHolChart_down h.hol
  smooth := h.smooth
  per := h.per
  eq := h.eq
  a_cls k m := by
    obtain ⟨s, hs⟩ := exists_polar_down h.hol
    exact (h.a_cls k m).congr (s₁ := s) fun p hp => by rw [(hs p hp).2]
  u_cls f hf k m := by
    obtain ⟨s, hs⟩ := exists_polar_down h.hol
    exact (h.u_cls f hf k m).congr (s₁ := s) fun p hp => by rw [(hs p hp).2]

theorem EndSystem.IsSmoothCylMap.restr {J : Q → ℝ × E →L[ℝ] ℝ × E} (h : W.IsSmoothCylMap J a u) (hs : W.IsSaturated U) :
    (W.restr U hU).IsSmoothCylMap J (fun y => a (pval hU y)) (fun y => u (pval hU y)) where
  smooth y hy := by
    have h1 := h.smooth (pval hU y) fun h' => hy ((EndSystem.pts_restr hs).2 h')
    exact ⟨h1.1.comp y (contMDiff_pval y), h1.2.comp y (contMDiff_pval y)⟩
  punct x hx := by
    obtain ⟨φ, A, c, q, h1⟩ := h.punct _ hx
    exact ⟨_, A, c, q, h1.restr⟩
  node x hx hx' := by
    obtain ⟨φ, c, h1⟩ := h.node _ ((EndSystem.pts_restr hs).1 hx) hx'
    exact ⟨_, c, h1.restr⟩
  pair x y hxy := h.pair _ _ hxy

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The restriction of the choice at a puncture.** -/
def PunctData.restr {x : (X.part U hU).S} (D : PunctData W J a u (pval hU x)) (hs : W.IsSaturated U) :
    PunctData (W.restr U hU) J (fun y => a (pval hU y)) (fun y => u (pval hU y)) x where
  φ := down hU D.φ x
  A := D.A
  c := D.c
  q := D.q
  end_ := D.end_.restr
  χ y := D.χ (pval hU y)
  smooth := D.smooth.comp contMDiff_pval
  supp y hy := by
    have h1 : tsupport (fun y => D.χ (pval hU y)) ⊆ pval hU ⁻¹' tsupport D.χ := closure_minimal (fun z hz => subset_tsupport D.χ hz) ((isClosed_tsupport D.χ).preimage continuous_pval)
    exact mem_down_source.2 (D.supp (h1 hy))
  near := continuous_pval.continuousAt.eventually D.near
  off x' hx' hne := continuous_pval.continuousAt.eventually (D.off _ ((EndSystem.pts_restr hs).1 hx') fun h' => hne (pval_injective h'))

/-- **The restriction of the trivializations at the punctures.** -/
def OrbitData.restr (𝒪 : OrbitData W J a u) : OrbitData (W.restr U hU) J (fun y => a (pval hU y)) (fun y => u (pval hU y)) where
  φ x := down hU (𝒪.φ ⟨pval hU x.1, x.2⟩) x.1
  ε x := 𝒪.ε ⟨pval hU x.1, x.2⟩
  c x := 𝒪.c ⟨pval hU x.1, x.2⟩
  P x := 𝒪.P ⟨pval hU x.1, x.2⟩
  γ x := 𝒪.γ ⟨pval hU x.1, x.2⟩
  end_ x :=
    { sign := (𝒪.end_ ⟨pval hU x.1, x.2⟩).sign
      reeb := (𝒪.end_ ⟨pval hU x.1, x.2⟩).reeb
      mem := (𝒪.end_ ⟨pval hU x.1, x.2⟩).mem
      adm := (𝒪.end_ ⟨pval hU x.1, x.2⟩).adm
      end_ := (𝒪.end_ ⟨pval hU x.1, x.2⟩).end_.restr }
  ψ x := 𝒪.ψ ⟨pval hU x.1, x.2⟩
  hψ x := 𝒪.hψ ⟨pval hU x.1, x.2⟩

lemma OrbitData.mu_restr (𝒪 : OrbitData W J a u) (x : (W.restr U hU).Γ) : (𝒪.restr (U := U) (hU := hU)).mu x = 𝒪.mu ⟨pval hU x.1, x.2⟩ := rfl

lemma OrbitData.sgn_restr (𝒪 : OrbitData W J a u) (x : (W.restr U hU).Γ) : (𝒪.restr (U := U) (hU := hU)).sgn x = 𝒪.sgn ⟨pval hU x.1, x.2⟩ := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

include 𝒜 in
/-- The term of order zero of the restriction. -/
lemma mapTerm_restr (h : W.IsSmoothCylMap J.Jtilde a u) {y : (X.part U hU).S} (hy : pval hU y ∉ W.pts) :
    mapTerm 𝒜 (fun y => a (pval hU y)) (fun y => u (pval hU y)) y = mapTerm 𝒜 a u (pval hU y) := by
  have h1 : (X.part U hU).d (ambMap Φ (fun y => a (pval hU y)) fun y => u (pval hU y)) y = X.d (ambMap Φ a u) (pval hU y) :=
    d_part (h := ambMap Φ a u) ((smooth_ambMap 𝒜 (h.smooth _ hy).1 (h.smooth _ hy).2).mdifferentiableAt (by simp))
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [mapTerm_apply, mapTerm_apply, h1]
  rfl

end Restr

/-! ## 3. The index of the map -/

namespace EndSystem.Partition

open NodedSurface EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (𝒰 : W.Partition I) {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

/-- The points of the parts. -/
lemma bijective_sigma (P : X.S → Prop) : Bijective fun q : Σ i, {y : (𝒰.surf i).S // P (𝒰.val i y)} => (⟨𝒰.val q.1 q.2.1, q.2.2⟩ : {y // P y}) := by
  constructor
  · rintro ⟨i, y, hy⟩ ⟨i', y', hy'⟩ e
    have e1 : 𝒰.val i y = 𝒰.val i' y' := congrArg Subtype.val e
    obtain rfl : i = i' := (𝒰.cover (𝒰.val i y)).unique (pval_mem y) (e1 ▸ pval_mem y')
    obtain rfl := pval_injective e1
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
    exact ⟨⟨i, y, hy⟩, rfl⟩

/-- Sums over the punctures are sums over the parts. -/
lemma sum_punct [Fintype W.Γ] [∀ i, Fintype (𝒰.sys i).Γ] {M : Type*} [AddCommMonoid M] (f : W.Γ → M) : ∑ x, f x = ∑ i, ∑ x : (𝒰.sys i).Γ, f ⟨𝒰.val i x.1, x.2⟩ := by
  let e : (Σ i, (𝒰.sys i).Γ) ≃ W.Γ := Equiv.ofBijective _ (𝒰.bijective_sigma (· ∈ W.Γ))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

/-- The constants at the punctures of the parts. -/
def constE : (W.Γ → ℝ × ℝ) ≃ₗ[ℝ] ∀ i, (𝒰.sys i).Γ → ℝ × ℝ :=
  LinearEquiv.ofBijective
    { toFun := fun z i x => z ⟨𝒰.val i x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ⟨fun z z' e => funext fun x => by
        obtain ⟨⟨i, y⟩, rfl⟩ := (𝒰.bijective_sigma (· ∈ W.Γ)).2 x
        exact congrFun (congrFun e i) y, fun z => by
        let e : (Σ i, (𝒰.sys i).Γ) ≃ W.Γ := Equiv.ofBijective _ (𝒰.bijective_sigma (· ∈ W.Γ))
        refine ⟨fun x => z (e.symm x).1 (e.symm x).2, funext fun i => funext fun x => ?_⟩
        have h1 : e.symm ⟨𝒰.val i x.1, x.2⟩ = ⟨i, x⟩ := e.symm_apply_eq.2 rfl
        change z (e.symm ⟨𝒰.val i x.1, x.2⟩).1 (e.symm ⟨𝒰.val i x.1, x.2⟩).2 = z i x
        rw [h1]⟩

lemma constE_apply (z : W.Γ → ℝ × ℝ) (i : I) (x : (𝒰.sys i).Γ) : 𝒰.constE z i x = z ⟨𝒰.val i x.1, x.2⟩ := rfl

/-- The restriction of the choices at the punctures. -/
def choice (D : PunctChoice W J a u) (i : I) : PunctChoice (𝒰.sys i) J (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) := fun x => (D ⟨𝒰.val i x.1, x.2⟩).restr (𝒰.sat i)

/-- The fields of the constants vanish at the points of the pairs. -/
lemma fields_node [Fintype W.Γ] (D : PunctChoice W J a u) (z : W.Γ → ℝ × ℝ) {x : X.S} (hx : x ∈ W.pts) (hx' : x ∉ W.Γ) : ∀ᶠ y in 𝓝 x, (D.fields 𝒜 h).X z y = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ x' : W.Γ, (D x').field 𝒜 (z x') y = 0 := eventually_all.2 fun x' =>
    ((D x').off x hx fun e => hx' (e ▸ x'.2)).mono fun y hy => by rw [PunctData.field, hy, zero_smul]
  filter_upwards [h1] with y hy
  have e : (D.fields 𝒜 h).X z y = ∑ x', (D x').field 𝒜 (z x') y := by
    change ((∑ i, ((D i).fields 𝒜 h (Or.inl i.2)).X ∘ₗ LinearMap.proj i : (W.Γ → ℝ × ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) z) y = _
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  rw [e]; exact Finset.sum_eq_zero fun x' _ => hy x'

/-- The fields of the restricted choices agree with the restrictions up to sections of every level. -/
theorem exists_sub_choice [Fintype W.Γ] [∀ i, Fintype (𝒰.sys i).Γ] (D : PunctChoice W J a u) (z : W.Γ → ℝ × ℝ) (i : I) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ r ∈ (mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).secs ℓ hℓ m, ∀ y ∉ (𝒰.sys i).pts,
      r y = (D.fields 𝒜 h).X z (𝒰.val i y) - ((𝒰.choice D i).fields 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).X (𝒰.constE z i) y := by
  have h' := h.restr (𝒰.sat i) (hU := 𝒰.closed i)
  refine ⟨_, mem_secs_of_zero (fun y hy => ?_) (fun y hy => ?_) (fun x hx => ?_) hℓ m, fun y _ => rfl⟩
  · have hy' : 𝒰.val i y ∉ W.pts := fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)
    exact (((D.fields 𝒜 h).smooth z _ hy').comp y (contMDiff_pval y)).sub (((𝒰.choice D i).fields 𝒜 h').smooth _ y hy)
  · have hy' : 𝒰.val i y ∉ W.pts := fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)
    rw [map_sub, ((𝒰.choice D i).fields 𝒜 h').proj _ y hy]
    exact congrArg (· - _) ((D.fields 𝒜 h).proj z _ hy')
  · have hx' := (pts_restr (𝒰.sat i)).1 hx
    by_cases hΓ : 𝒰.val i x ∈ W.Γ
    · filter_upwards [continuous_pval.continuousAt.eventually (D.fields_near 𝒜 h z ⟨_, hΓ⟩), (𝒰.choice D i).fields_near 𝒜 h' (𝒰.constE z i) ⟨x, hΓ⟩] with y h1 h2
      refine sub_eq_zero.2 (h1.trans (Eq.trans ?_ h2.symm))
      rfl
    · filter_upwards [continuous_pval.continuousAt.eventually (fields_node 𝒜 h D z hx' hΓ), fields_node 𝒜 h' (𝒰.choice D i) (𝒰.constE z i) hx hΓ] with y h1 h2
      exact sub_eq_zero.2 (h1.trans h2.symm)

/-- **The index of the linearized operator is additive**, for the restrictions of the choices at the punctures. -/
theorem index_choice [Fintype W.Γ] [∀ i, Fintype (𝒰.sys i).Γ] (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    (hF : ∀ i, (((𝒰.choice D i).fields 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m).IsFredholm) :
    ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).IsFredholm ∧
      fredholmIndex ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
        ∑ i, fredholmIndex (((𝒰.choice D i).fields 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) :=
  𝒰.index_crFull (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ hy => mapTerm_restr 𝒜 h fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)) _ _ _ _ _ _ 𝒰.constE hℓ m
    (fun z i => 𝒰.exists_sub_choice 𝒜 h D z i _ m) hF

/-- The restrictions of the trivializations at the punctures. -/
def orbits (𝒪 : OrbitData W J a u) (i : I) : OrbitData (𝒰.sys i) J (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) := 𝒪.restr

variable [∀ i, Nonempty (𝒰.surf i).S] [Fintype W.Γ] [∀ i, Fintype (𝒰.sys i).Γ] [Nonempty X.S]

/-- **The index of the linearized operator is additive over the parts of the surface**, for a map with ends over periodic orbits; all choices at the punctures are arbitrary. -/
theorem index_map (ho : HasOrbitEnds W J a u) (D : PunctChoice W J a u) (D' : ∀ i, PunctChoice (𝒰.sys i) J (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y))) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
      ∑ i, fredholmIndex (((D' i).fields 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) := by
  obtain ⟨𝒪⟩ := OrbitData.exists_of_ends ho
  rw [(𝒰.index_choice 𝒜 h D hℓ m fun i => ((𝒰.orbits 𝒪 i).index_full_all 𝒜 _ _ hℓ m).1).2]
  exact Finset.sum_congr rfl fun i _ => ((𝒰.orbits 𝒪 i).index_full_all 𝒜 _ _ hℓ m).2.trans ((𝒰.orbits 𝒪 i).index_full_all 𝒜 _ _ hℓ m).2.symm

/-- The numbers of punctures. -/
lemma ncard_punct : W.Γ.ncard = ∑ i, (𝒰.sys i).Γ.ncard := by
  have h1 := 𝒰.sum_punct fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using h1

/-- The numbers of nodal pairs. -/
lemma ncard_pairs : W.D.ncard = ∑ i, (𝒰.sys i).D.ncard := by
  have hfin : ∀ i, Finite (𝒰.sys i).D := fun i => ((𝒰.surf i).finite_nodes.subset (𝒰.sys i).sub).to_subtype
  let f : (Σ i, (𝒰.sys i).D) → W.D := fun q => ⟨Sym2.map (𝒰.val q.1) q.2.1, q.2.2⟩
  have hf : Bijective f := by
    constructor
    · rintro ⟨i, p, hp⟩ ⟨i', p', hp'⟩ e
      have e1 : Sym2.map (𝒰.val i) p = Sym2.map (𝒰.val i') p' := congrArg Subtype.val e
      obtain rfl : i = i' := by
        induction p with | _ x y
        have h2 : 𝒰.val i x ∈ Sym2.map (𝒰.val i') p' := by rw [← e1]; exact Sym2.mem_map.2 ⟨x, Sym2.mem_mk_left _ _, rfl⟩
        obtain ⟨x', -, h3⟩ := Sym2.mem_map.1 h2
        exact (𝒰.cover (𝒰.val i x)).unique (pval_mem x) (h3 ▸ pval_mem x')
      obtain rfl := Sym2.map.injective pval_injective e1
      rfl
    · rintro ⟨p, hp⟩
      induction p with | _ x y
      obtain ⟨i, x, rfl⟩ := 𝒰.exists_val x
      obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed i) (𝒰.sat i _ _ hp (pval_mem x))
      exact ⟨⟨i, s(x, y), hp⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => Nat.card_coe_set_eq _

/-- The Euler characteristics. -/
lemma chi_add : (1 + X.conn.nodes.ncard - X.conn.arithGenus : ℤ) = ∑ i, (1 + (𝒰.surf i).conn.nodes.ncard - (𝒰.surf i).conn.arithGenus : ℤ) := by
  have h1 : (1 + X.conn.nodes.ncard - X.conn.arithGenus : ℤ) = halfEuler (univ : Set X.S) := (NodedSurface.halfEuler_nodal X.conn).symm
  have h2 : ∀ i, (1 + (𝒰.surf i).conn.nodes.ncard - (𝒰.surf i).conn.arithGenus : ℤ) = halfEuler (univ : Set (𝒰.surf i).S) := fun i => (NodedSurface.halfEuler_nodal (𝒰.surf i).conn).symm
  rw [h1, halfEuler_iUnion (W := fun i => (𝒰.U i : Set X.S)) 𝒰.cover]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2]
  let e := (isOpenEmbedding_pval (hU := 𝒰.closed i)).toOpenPartialHomeomorph _
  have h3 : e.source = univ := rfl
  have h4 : e.target = (𝒰.U i : Set X.S) := by
    have h5 : e.target = range (pval (𝒰.closed i)) := by simp [e]
    rw [h5]; exact Subtype.range_coe
  rw [← h3, ← h4]
  exact (halfEuler_eq e (h3 ▸ isClosed_univ) (h4 ▸ 𝒰.closed i)).symm

/-- **`Σ ε_x μ(P_x) + 2 c₁` is additive**, for independent choices of the trivializations at the punctures. -/
theorem c1_add' (𝒪 : OrbitData W J a u) (𝒪' : ∀ i, OrbitData (𝒰.sys i) J (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y))) :
    ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.c1 𝒜 h = ∑ i, (∑ x, (𝒪' i).sgn x * (𝒪' i).mu x + 2 * (𝒪' i).c1 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) := by
  obtain ⟨D⟩ := nonempty_punctChoice h
  have h1 := 𝒰.index_map 𝒜 h 𝒪.hasOrbitEnds D (𝒰.choice D) le_rfl 0
  rw [(𝒪.index_full_all 𝒜 h D le_rfl 0).2, Finset.sum_congr rfl fun i _ => ((𝒪' i).index_full_all 𝒜 _ (𝒰.choice D i) le_rfl 0).2] at h1
  have h2 := 𝒰.chi_add
  have h3 := 𝒰.ncard_punct
  have h4 := 𝒰.ncard_pairs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2 ⊢
  rw [h3, h4] at h1
  push_cast at h1
  linear_combination h1 - 2 * (n : ℤ) * h2

/-- **`c₁` is additive** over the parts of the surface, relative to the same trivializations. -/
theorem c1_add (𝒪 : OrbitData W J a u) : 𝒪.c1 𝒜 h = ∑ i, (𝒰.orbits 𝒪 i).c1 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i)) := by
  have h1 := 𝒰.c1_add' 𝒜 h 𝒪 (𝒰.orbits 𝒪)
  have h2 : ∑ x, 𝒪.sgn x * 𝒪.mu x = ∑ i, ∑ x, (𝒰.orbits 𝒪 i).sgn x * (𝒰.orbits 𝒪 i).mu x := 𝒰.sum_punct fun x => 𝒪.sgn x * 𝒪.mu x
  rw [Finset.sum_add_distrib, h2, ← Finset.mul_sum] at h1
  linarith

end EndSystem.Partition

end SFT
