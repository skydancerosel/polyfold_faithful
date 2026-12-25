import SFT.Building.NeckPair
import SFT.Building.NeckPatchingAt
import SFT.Filler.GluedFamilySmooth

/-!
# The gluing parameters of a pair

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 (Theorem 11.3, stated there without proof), Lemma 18.13;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 and §4.5.

The parameters of a neck which change the gluing but not the map without gluing: at a periodic orbit these are `(r, c, c')`, where `r ≥ 0` determines the gluing length and `c`, `c'` are the translations in
the direction of `ℝ`; at a node the gluing parameter `a ∈ ℂ`. The phases at the orbit and the value at the node are fixed.

* `GluingFamily`: a family of operators of a neck, over a partial quadrant in a space of finite dimension, which is sc-smooth and has the properties `NeckOpFamilyAt` at every parameter near `0`, with one
  number `σ` and one neighbourhood for all levels.
* **`gluingFamily_linGlued`**: the operators `linGlued`, over a linear space of parameters which do not change the operator without gluing.
* **`exists_orbitGluing`**, **`exists_nodeGluing`**: these families for the ends of a map at a periodic orbit and at a node, with the weights of the map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler
open SFT.Orbit (CRData)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Families over the gluing parameters -/

section Family

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι]

/-- **A family of operators of a neck over the gluing parameters** `b` in a partial quadrant `Ct`. For `b = 0` there is no gluing. -/
structure GluingFamily (𝒯 : NeckTriv B A 𝓔 ι) {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Ct : Set V)
    (L : V → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))) : Prop where
  quadrant : IsPartialQuadrant (ScBanach.const V) Ct
  zero_mem : (0 : V) ∈ Ct
  family : ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧ ∀ b : ↥Ct, b.1 ∈ O → NeckOpFamilyAt 𝒯 b (fun b : ↥Ct => L b) (L 0) σ
  smooth : ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧ IsScSmooth (E := (ScBanach.const V).prod (pairSc (ℓ + 1) δ h0 hmono (Option ι))) (F := pairSc ℓ δ h0 hmono (Option ι)) {q | q.1 ∈ O} fun q => L q.1 0 q.2

/-- A linear change of the parameters of an sc-smooth family. -/
theorem isScSmooth_comp_fst {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Y Z : ScBanach}
    {T : P → ScOperator Y Z} {O : Set P} (hO : IsOpen O) (h : IsScSmooth (E := (ScBanach.const P).prod Y) (F := Z) {q | q.1 ∈ O} fun q => T q.1 0 q.2) (j : V →L[ℝ] P) :
    IsScSmooth (E := (ScBanach.const V).prod Y) (F := Z) {q | q.1 ∈ j ⁻¹' O} fun q => T (j q.1) 0 q.2 := by
  have hO' : IsOpen (j ⁻¹' O) := hO.preimage j.continuous
  let ιj : ScOperator ((ScBanach.const V).prod Y) ((ScBanach.const P).prod Y) := ⟨fun m => (j.comp (ContinuousLinearMap.fst ℝ V (Y m))).prod (ContinuousLinearMap.snd ℝ V (Y m)), fun _ _ => rfl⟩
  exact IsScSmooth.comp (isScDomain_famDom hO') (isScDomain_famDom hO) h (ιj.isScSmooth (isScDomain_famDom hO')) fun q hq => hq

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ] (𝒯 : NeckTriv B A 𝓔 ι)
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {T : ℝ} (hC : IsCRNeck N Dx Dy T) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
  (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0)

variable (N Dx Dy) in
/-- The family over a linear space of parameters is sc-smooth. -/
theorem isScSmooth_linGlued_comp (h1 : (0 : P) ∈ N.D) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →L[ℝ] P) :
    ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧ IsScSmooth (E := (ScBanach.const V).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (F := pairSc ℓ δ h0.le hmono (Option ι)) {q | q.1 ∈ O}
      fun q => linGlued N Dx Dy hℓ δ h0 hmono hβ hh (j q.1) 0 q.2 := by
  have hO : IsOpen (j ⁻¹' N.D) := N.isOpen_D.preimage j.continuous
  refine ⟨j ⁻¹' N.D, hO, by rw [mem_preimage, map_zero]; exact h1, ?_⟩
  exact isScSmooth_comp_fst (T := fun v => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v) N.isOpen_D (isScSmooth_linGlued N Dx Dy hℓ δ h0 hmono hβ hh) j

include hC h1 ha in
/-- **The operators `𝓛'_{j(b)}` form such a family**, if `j` is a linear map into the parameters of the neck and the operator without gluing is the same for all `j(b)`. -/
theorem gluingFamily_linGlued (hloc : 𝒯.IsLocal (linPairAt Dx Dy hℓ δ h0 hmono 0 hh)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →L[ℝ] P)
    (hj : ∀ b, linPairAt Dx Dy hℓ δ h0 hmono (j b) hh = linPairAt Dx Dy hℓ δ h0 hmono 0 hh) (hQ : IsPartialQuadrant (ScBanach.const V) (j ⁻¹' N.C))
    (hpar : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ s > 0, (∀ v, ‖v‖ < s → N.a v ≠ 0 → 14 + 2 * σ ≤ glLength (N.a v)) ∧
      ∀ v₀ : ↥(N.D ∩ N.C), ‖v₀.1‖ < s → ∀ (m : ℕ) (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
        (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
        Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v) v₀ m (fun _ => c) fun _ => c')) :
    GluingFamily 𝒯 (j ⁻¹' N.C) fun b => linGlued N Dx Dy hℓ δ h0 hmono hβ hh (j b) where
  quadrant := hQ
  zero_mem := by rw [mem_preimage, map_zero]; exact h1.2
  family := by
    classical
    obtain ⟨σ₀, -, H⟩ := hpar
    refine ⟨σ₀, fun σ hσ => ?_⟩
    obtain ⟨s, hs, H1, H2⟩ := H σ hσ
    have e0 : linGlued N Dx Dy hℓ δ h0 hmono hβ hh (j 0) = linPairAt Dx Dy hℓ δ h0 hmono 0 hh := by
      rw [map_zero]
      exact ScOperator.ext_base (ContinuousLinearMap.ext fun k => linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha 0 k)
    refine ⟨j ⁻¹' (N.D ∩ ball 0 s), (N.isOpen_D.inter isOpen_ball).preimage j.continuous, by rw [mem_preimage, map_zero]; exact ⟨h1.1, mem_ball_self hs⟩, fun b hb => ?_⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : ↥(j ⁻¹' N.C) → ↥(N.D ∩ N.C), ∀ b : ↥(j ⁻¹' N.C), j b.1 ∈ N.D → (θ b).1 = j b.1 :=
      ⟨fun b => if h : j b.1 ∈ N.D then ⟨j b.1, h, b.2⟩ else ⟨0, h1⟩, fun b h => by simp only [dif_pos h]⟩
    have hev : ∀ᶠ b' : ↥(j ⁻¹' N.C) in 𝓝 b, j b'.1 ∈ N.D := (j.continuous.comp continuous_subtype_val).continuousAt.eventually (N.isOpen_D.mem_nhds hb.1)
    have hb' := hθ b hb.1
    have hc : ContinuousAt θ b := by
      refine tendsto_subtype_rng.2 ?_
      rw [hb']
      exact ((j.continuous.comp continuous_subtype_val).tendsto b).congr' (hev.mono fun b' h => (hθ b' h).symm)
    have hq : ‖(θ b).1‖ < s := by rw [hb']; exact mem_ball_zero_iff.1 hb.2
    have e1 : linPairAt Dx Dy hℓ δ h0 hmono (θ b).1 hh = linPairAt Dx Dy hℓ δ h0 hmono 0 hh := by rw [hb', hj]
    have h3 := neckFamilyAt_linGlued 𝒯 hC hℓ h0 hmono hβ hh (q := θ b) (by rw [e1]; exact hloc) (σ := σ)
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds hq)).mono fun v hv => H1 v hv) fun m c c' => H2 (θ b) hq m c c'
    rw [e1] at h3
    rw [e0]
    exact (h3.comap hc).congr (hev.mono fun b' h => by rw [hθ b' h])
  smooth := isScSmooth_linGlued_comp N Dx Dy hℓ h0 hmono hβ hh h1.1 j

end Family

/-! ## 2. The parameters at an orbit and at a node -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- `(r, c, c') ↦ (r, (c, c', 0, 0))`: the parameters which leave the phases `m` and `ϑ` unchanged. -/
def orbGl : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × Par4 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0))

lemma orbGl_apply (b : ℝ × ℝ × ℝ) : orbGl b = (b.1, (b.2.1, b.2.2, 0, 0)) := rfl

lemma phX_orbGl (p₀ : Par4) (b : ℝ × ℝ × ℝ) : phX p₀ (orbGl b) = phX p₀ 0 := by simp [phX, orbGl_apply]

lemma phY_orbGl (k : ℤ) (p₀ : Par4) (b : ℝ × ℝ × ℝ) : phY k p₀ (orbGl b) = phY k p₀ 0 := by simp [phY, orbGl_apply]

/-- **The families `linGlued` over the gluing parameters**: at a periodic orbit over `(r, c, c')`, `r ≥ 0`, and at a node over `a ∈ ℂ`. In both cases `h₀` is a smooth element, and the data are those of
`J̃` in a chart of `Q`. -/
inductive IsGluingNeck [T2Space Q] {ι : Type} [Fintype ι] [DecidableEq ι] (J : H.CompatibleJ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (_ : Set V) (_ : V → ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι))), Prop
  | orbit {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι)
      {𝒥 : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (hE : c₀.Extends J 𝒥) (p₀ : Par4)
      {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) :
      IsGluingNeck J h0 hmono hℓ hβ (ℝ × ℝ × ℝ) {b | 0 ≤ b.1}
        fun b => linGlued (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀) (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh (orbGl b)
  | node {𝒥 : ℂ × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥) {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) {q₀ : Q} (hq : q₀ ∈ κ.source)
      (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ (fun z => 𝒥 (0, z)) q) (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4)
      {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) :
      IsGluingNeck J h0 hmono hℓ hβ ℂ univ
        fun a => linGlued (Node.neck hJ (contDiff_const (c := κ q₀)) isOpen_ball contDiffOn_id hg4) (Node.crData hJ (contDiff_const (c := κ q₀))) (Node.crData hJ (contDiff_const (c := κ q₀)))
          hℓ δ h0 hmono hβ hh a

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ}
  (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

section Orbit

variable [T2Space Q] [DecidableEq ι] {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {P : PeriodicOrbit E Q} {γ γ₁ γ₂ : EmbeddedLoop E Q}

include 𝒜 in
/-- **The gluing parameters at an orbit**, in the situation of `exists_orbitNeck`. -/
theorem exists_orbitGluing (hι : Fintype.card ι = finrank ℝ E) {cx cy : ℝ} (h1 : OrbitEndAt W J a u (𝓔.x true) (𝓔.φ true) 1 cx P γ₁) (h2 : OrbitEndAt W J a u (𝓔.x false) (𝓔.φ false) (-1) cy P γ₂)
    (hγ : γ ∈ P.reps) (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι) {e : OpenPartialHomeomorph Q (ι → ℝ)} (e1 : e.source = c₀.U) (e2 : ⇑e = c₀.Φ) (e3 : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target)
    {𝒥 : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (hE : c₀.Extends J 𝒥) (p₀ : Par4)
    (l1 : ∀ t : ℝ, γ₁.1 ((1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * t + phX p₀ 0 : ℝ) : S¹)) (l2 : ∀ t : ℝ, γ₂.1 ((-1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * (-t) + phY P.k p₀ 0 : ℝ) : S¹))
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)),
      GluingFamily 𝒯 {b : ℝ × ℝ × ℝ | 0 ≤ b.1}
        fun b => linGlued (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀) (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh (orbGl b) := by
  have hκ : IsDiffeoChart E e := ⟨by rw [e1, e2]; exact c₀.smooth, e3⟩
  have hc : ∀ q ∈ c₀.U, IsChartJ J e 𝒥 q := fun q hq a' ξ => by
    have := hE q hq a' ξ
    rw [← e2] at this
    exact this
  let q : Bool → ℝ → Q := fun b t => if b then γ₁.1 ((1 * P.k * t : ℝ) : S¹) else γ₂.1 ((-1 * P.k * t : ℝ) : S¹)
  have hqU : ∀ b t, q b t ∈ c₀.U := fun b t => by
    cases b
    · change γ₂.1 _ ∈ _; rw [l2]; exact c₀.mem _
    · change γ₁.1 _ ∈ _; rw [l1]; exact c₀.mem _
  have hJ : ∀ b t, ∀ᶠ q' in 𝓝 (q b t), IsChartJ J e 𝒥 q' := fun b t => eventually_of_mem (c₀.isOpen.mem_nhds (hqU b t)) hc
  have hw : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi := fun m => ⟨by rw [← 𝓔.wt true m]; exact h1.adm m, hδ m⟩
  obtain ⟨𝒯, h₀, f₀, a1, a2, hh, a3, a4, -⟩ := exists_neckTriv 𝒜 h 𝓔 (Dx := c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (Dy := c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀))
    (A := fun b => if b then 1 * P.T else -1 * P.T) (c := fun b => if b then cx else cy) (q := q) hℓ h0 hmono
    (fun b => by cases b; exacts [h2.end_, h1.end_]) hκ (fun b t => by rw [e1]; exact hqU b t) (hJ true) (hJ false)
    (fun t => by rw [e2]; exact congrArg c₀.Φ (l1 t)) (fun t => by rw [e2]; exact congrArg c₀.Φ (l2 t))
  refine ⟨𝒯, h₀, hh, ?_⟩
  obtain ⟨ρ, b1, b2, b3, b4⟩ := exists_sup_weight h0 hmono fun m => (hw m).2
  obtain ⟨Ψ, g1, g2⟩ := exists_neckFrame_rep (J := J) c₀ hι hA h1.reeb γ.2 hγ hE p₀ (closedBall 0 1) b1 (fun μ hμ => b4 _ fun m => le_abs_of_admissible (hw m).1 hμ) b2
  have hC := isCRNeck_orbit h1.reeb hγ c₀ hA hE p₀
  have hz := zero_mem_neck c₀ γ.2 hA (k_ne_zero P) P.T_pos p₀
  exact gluingFamily_linGlued 𝒯 hC hℓ h0 hmono hβ hh hz (coreGl_zero P.T (p₀ + 0)) (isLocal_linPairAt 𝒯 hℓ h0 hmono hh a3 a1 a2 fun b y _ => a4 b y) orbGl
    (fun b => linPairAt_congr hℓ δ h0 hmono hh (fun _ => rfl) (fun _ => rfl) (fun t => congrArg (fun x => c₀.hat (P.k * t + x)) (phX_orbGl p₀ b)) fun t => congrArg (fun x => c₀.hat (P.k * t + x)) (phY_orbGl P.k p₀ b))
    isPartialQuadrant_nonneg (exists_localPar_linGlued_at g2 hC (isCompact_closedBall _ _) (closedBall_mem_nhds _ one_pos) hz (coreGl_zero P.T (p₀ + 0)) hℓ δ h0 hmono (fun m => by rw [g1]; exact b3 m) hβ hh)

end Orbit

section Node

variable [DecidableEq ι] {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {𝒥 : ℂ × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥)

include 𝒜 in
/-- **The gluing parameter at a node**, in the situation of `exists_nodeNeck`. -/
theorem exists_nodeGluing {cx cy : ℝ} {q₀ : Q} (h1 : CylEndAt W J.Jtilde a u (𝓔.x true) (𝓔.φ true) 0 cx fun _ => q₀) (h2 : CylEndAt W J.Jtilde a u (𝓔.x false) (𝓔.φ false) 0 cy fun _ => q₀)
    {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) (hq : q₀ ∈ κ.source) (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ (fun z => 𝒥 (0, z)) q)
    (hJ2 : ∀ᶠ x in 𝓝 ((0 : ℂ), κ q₀), ∀ v, 𝒥 x (𝒥 x v) = -v) (hJc : ∀ a z, 𝒥 (a, z) = 𝒥 (0, z)) (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)),
      GluingFamily 𝒯 (univ : Set ℂ) fun a => linGlued (Node.neck hJ (contDiff_const (c := κ q₀)) isOpen_ball contDiffOn_id hg4) (Node.crData hJ (contDiff_const (c := κ q₀)))
        (Node.crData hJ (contDiff_const (c := κ q₀))) hℓ δ h0 hmono hβ hh a := by
  have hb : ContDiff ℝ ∞ fun _ : ℂ => κ q₀ := contDiff_const
  obtain ⟨𝒯, h₀, f₀, a1, a2, hh, a3, a4, -⟩ := exists_neckTriv 𝒜 h 𝓔 (Dx := Node.crData hJ hb) (Dy := Node.crData hJ hb) (A := fun _ => 0) (c := fun b => if b then cx else cy)
    (q := fun _ _ => q₀) hℓ h0 hmono (fun b => by cases b; exacts [h2, h1]) hκ (fun _ _ => hq) (fun _ => hc) (fun _ => hc) (fun _ => rfl) fun _ => rfl
  refine ⟨𝒯, h₀, hh, ?_⟩
  obtain ⟨K, hK0, hK, Ψ, g1, g2⟩ := SFT.Filler.exists_neckFrame_node hJ hb isOpen_ball contDiffOn_id hg4 hJ2
  have hC := isCRNeck_node hJ hb isOpen_ball contDiffOn_id hg4
  have hz : (0 : ℂ) ∈ (Node.neck hJ hb isOpen_ball contDiffOn_id hg4).D ∩ (Node.neck hJ hb isOpen_ball contDiffOn_id hg4).C := ⟨mem_ball_self (by norm_num), mem_univ _⟩
  exact gluingFamily_linGlued 𝒯 hC hℓ h0 hmono hβ hh hz rfl (isLocal_linPairAt 𝒯 hℓ h0 hmono hh a3 a1 a2 fun b y _ => a4 b y) (ContinuousLinearMap.id ℝ ℂ)
    (fun b => linPairAt_congr hℓ δ h0 hmono hh (fun z => hJc _ z) (fun z => hJc _ z) (fun _ => rfl) fun _ => rfl) (isPartialQuadrant_univ _)
    (exists_localPar_linGlued_at g2 hC hK hK0 hz rfl hℓ δ h0 hmono (fun m => by rw [g1]; exact hδ m) hβ hh)

end Node

end SFT
