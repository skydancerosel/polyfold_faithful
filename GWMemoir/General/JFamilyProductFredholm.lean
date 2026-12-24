import GWMemoir.General.JFamilyProductBundle
import GWMemoir.General.JFamilyPathEstimates
import GWMemoir.General.JFamilyGluingType

/-!
# The Cauchy–Riemann sections along a path are sc-Fredholm over `ℝ × O`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8, 4.12, 4.23, 4.25 and Theorem 1.12 with the
paragraph after Remark 1.13.

Let `J_t` be a path of almost complex structures compatible with `ω`, and `O` the parameter set of a good uniformizing family.  The
sections `s(t, q)` of the strong bundle `K̂ → O` for `J_0` form one section over `ℝ × O` of the pull-back of `K̂`.  Its filled version
is `f̂_{J_0} + χ(t) ĝ_S`, and the linearization of the filler at a point of `ℝ × O` is the composition of that for `J_t` with the
isomorphism `Θ(p)`.  With the estimates of Propositions 4.23 and 4.25 for the filled section the section over `ℝ × O` is a tame
sc-Fredholm section.

## Main results

* `IsFibreMap.scDeriv_mul_of_eq_zero`: `D(M f)(p) = M(p) ∘ Df(p)` at the zeros of `f`;
* `GoodData.hatRho_fillChange`: `ρ_a Θ(p) = Θ(p) ρ_a`;
* `GoodData.exists_crossComplement_equiv`: the linearization of `[1 - ρ_a](f̂_J + c ĝ_S)` at a point of `O`;
* **`PathChart.exists_arcComplement_equiv`**: Proposition 4.12 for the family;
* **`PathChart.prop_4_7_arc`**, **`PathChart.chartProps_arc`**: Propositions 4.7 and 4.8 for the section over `ℝ × O`;
* **`pathSectionsFredholm_of_familyEstimates`**: the sections over `ℝ × O_i` are tame sc-Fredholm sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Two general statements -/

/-- **`D(M f)(p) = M(p) ∘ Df(p)`** if `f(p) = 0`. -/
theorem IsFibreMap.scDeriv_mul_of_eq_zero {E X Y : ScBanach} {U : Set (E 0)} {M : E 0 → X 0 →L[ℝ] Y 0} (hM : IsFibreMap U M)
    (hU : IsOpen U) {f : E 0 → X 0} (hf : IsScSmooth U f) {F : E 0 → Y 0} (hFf : ∀ p ∈ U, F p = M p (f p)) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) (h0 : f (E.toBase 1 x) = 0) (h : E 0) :
    scDeriv U F x h = M (E.toBase 1 x) (scDeriv U f x h) := by
  have hl : levelMap f 1 x = 0 := X.toBase_injective 1 (by rw [hf.isSc1.isSc0.toBase_levelMap hx, h0, map_zero])
  rw [hM.scDeriv_mul hU hf hFf hx h, hl, add_eq_left]
  have h1 := p1ncd_hasFDerivAt (E := E.prod X) (isOpen_fibreDom hU) hM.smooth.isSc1 (x := ((x, 0) : (E.prod X) 1))
    ⟨hx, mem_univ _⟩
  have h2 : HasFDerivAt (fun s : E 1 => ((s, 0) : E 1 × X 1)) (ContinuousLinearMap.inl ℝ (E 1) (X 1)) x :=
    hasFDerivAt_prodMk_left x 0
  have h3 := HasFDerivAt.comp x (g := fun q : E 1 × X 1 => M (E.toBase 1 q.1) (X.toBase 1 q.2))
    (f := fun s : E 1 => ((s, 0) : E 1 × X 1)) h1 h2
  have h4 : HasFDerivAt ((fun q : E 1 × X 1 => M (E.toBase 1 q.1) (X.toBase 1 q.2)) ∘ fun s : E 1 => ((s, 0) : E 1 × X 1))
      (0 : E 1 →L[ℝ] Y 0) x := by
    refine (hasFDerivAt_const (0 : Y 0) x).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change M (E.toBase 1 s) (X.toBase 1 0) = 0
    rw [map_zero, map_zero]
  have h5 := h3.unique h4
  let T : E 0 →L[ℝ] Y 0 := (scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
    ((x, 0) : (E.prod X) 1)).comp (ContinuousLinearMap.inl ℝ (E 0) (X 0))
  have h6 : T = 0 := by
    refine clm_ext_level_one fun s => ?_
    refine Eq.trans ?_ (congrArg (fun L : E 1 →L[ℝ] Y 0 => L s) h5)
    change scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, 0) : (E.prod X) 1)
      ((E.toBase 1 s, 0) : E 0 × X 0) = scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
        ((x, 0) : (E.prod X) 1) ((E.toBase 1 s, X.toBase 1 0) : E 0 × X 0)
    rw [map_zero (X.toBase 1)]
  exact congrArg (fun L : E 0 →L[ℝ] Y 0 => L h) h6

/-- Two bounded operators which are inverse to each other on two subspaces give an isomorphism of these. -/
theorem exists_equiv_of_inverse_on {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →L[ℝ] Y) (g : Y →L[ℝ] X) {K : Submodule ℝ X} {K' : Submodule ℝ Y} (hf : ∀ x ∈ K, f x ∈ K') (hg : ∀ y ∈ K', g y ∈ K)
    (h1 : ∀ x ∈ K, g (f x) = x) (h2 : ∀ y ∈ K', f (g y) = y) : ∃ Φ : K ≃L[ℝ] K', ∀ v, (Φ v : Y) = f v :=
  ⟨ContinuousLinearEquiv.equivOfInverse ((f.comp K.subtypeL).codRestrict K' fun v => hf _ v.2)
    ((g.comp K'.subtypeL).codRestrict K fun v => hg _ v.2) (fun v => Subtype.ext (h1 _ v.2)) (fun v => Subtype.ext (h2 _ v.2)),
    fun _ => rfl⟩

/-- **The filler for a family** `F(t, p) = f(p) + c(t) g(p)`: at a point `(t, p)` an isomorphism of `ker Dr(p)` onto `R` given by
`D(f + c(t) g)(p)` gives an isomorphism of the kernel of the linearization of `(t, p) ↦ (t, r(p))` onto `R` given by `DF(t, p)`. -/
theorem ParameterLine.exists_equiv_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W WT Z : ScBanach} (L : ParameterLine (parDom V W) (parDom V WT)) (hL : ∀ x : (parDom V WT) 0, (L.proj 0 x).1 = x.1)
    {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} (D : P1BgBase O Φ) {f g : (parDom V W) 0 → Z 0}
    (hf : IsScSmooth D.r.U f) (hg : IsScSmooth D.r.U g) (hfg : ∀ s : ℝ, IsScSmooth D.r.U fun p => f p + s • g p)
    {c : ℝ → ℝ} (hc : Differentiable ℝ c) {F : (parDom V WT) 0 → Z 0} (hF : IsScSmooth (L.lineBase hL D).r.U F)
    (hFf : ∀ y ∈ (L.lineBase hL D).r.U, F y = f (L.proj 0 y) + c (L.coord y) • g (L.proj 0 y))
    {x : (parDom V WT) 1} (hx : x ∈ (parDom V WT).lvlSet (L.lineBase hL D).r.U 1)
    (hx' : L.proj 1 x ∈ (parDom V W).lvlSet D.r.U 1) {R : Submodule ℝ (Z 0)}
    (h : ∃ Ψ : LinearMap.ker (scDeriv D.r.U D.r (L.proj 1 x) : (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0) ≃L[ℝ] R,
      ∀ v, (Ψ v : Z 0) = scDeriv D.r.U (fun p => f p + c (L.coord ((parDom V WT).toBase 1 x)) • g p) (L.proj 1 x) (v : (parDom V W) 0)) :
    ∃ Ψ : LinearMap.ker (scDeriv (L.lineBase hL D).r.U (L.lineBase hL D).r x : (parDom V WT) 0 →ₗ[ℝ] (parDom V WT) 0) ≃L[ℝ] R,
      ∀ v, (Ψ v : Z 0) = scDeriv (L.lineBase hL D).r.U F x (v : (parDom V WT) 0) := by
  obtain ⟨Φ₂, h₂⟩ := h
  have hz := fun w => L.scDeriv_lineBase_eq_zero_iff hL D hx hx' w
  obtain ⟨Φ₁, h₁⟩ := exists_equiv_of_inverse_on (L.proj 0) (L.sec 0)
    (K := LinearMap.ker (scDeriv (L.lineBase hL D).r.U (L.lineBase hL D).r x : (parDom V WT) 0 →ₗ[ℝ] (parDom V WT) 0))
    (K' := LinearMap.ker (scDeriv D.r.U D.r (L.proj 1 x) : (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0))
    (fun w hw => ((hz w).1 hw).2)
    (fun h hh => (hz _).2 ⟨L.coord_sec h, by rw [L.proj_sec]; exact hh⟩)
    (fun w hw => by
      have h := L.decomp w
      rw [((hz w).1 hw).1, zero_smul, add_zero] at h
      exact h.symm)
    fun h _ => L.proj_sec h
  refine ⟨Φ₁.trans Φ₂, fun w => (h₂ _).trans ?_⟩
  rw [scDeriv_family L D.isOpen hf hg hfg (L.lineBase hL D).isOpen (fun y hy => hy) hc hF hFf hx (w : (parDom V WT) 0),
    ((hz _).1 w.2).1, mul_zero, zero_smul, add_zero]
  exact congrArg _ (h₁ w)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

namespace GoodData

/-! ## 2. The filler for a fixed parameter -/

section Fixed

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {J' J : AlmostComplexStructure E Q} {o : NodeOrder α.dom} {β : ℝ → ℝ}
  (hβ : IsCutoff β) (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J) (S : AntiField J)

variable (o) in
/-- **`ρ_a Θ(p) ξ = Θ(p) ρ_a ξ`.** -/
theorem hatRho_fillChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) :
    D.hatRho J o hβ p.1 (fillChange hβ hU' hU B p ξ) = fillChange hβ hU' hU B p (D.hatRho J' o hβ p.1 ξ) := by
  refine D.centre.form_injective (JJ := D.JJ J) ?_
  change D.formOf J _ = D.formOf J _
  rw [formOf_hatRho o hβ hp.2, projForm_fillChange hβ hU' hU B hp, formOf_fillChange hβ hU' hU B hp, formOf_hatRho o hβ hp.2]

variable (o) in
/-- The map `[1 - ρ_a] ĝ_S`. -/
def crossComplement (p : D.ParSp 0) : D.Fu J 0 := crossFill hβ hU S p - D.hatRho J o hβ p.1 (crossFill hβ hU S p)

lemma isScSmooth_crossComplement : IsScSmooth (D.fillOpen J o hβ) (crossComplement o hβ hU S) := by
  have hD := (D.fillBase J o hβ).r.isScDomain
  have hf : IsScSmooth (D.fillOpen J o hβ) (crossFill hβ hU S) :=
    (isScSmooth_crossFill hβ hU S).of_subset hD (fillOpen_subset o hβ)
  have hW : IsScDomain (parDom (α.dom.nodes → ℂ) (D.hatFam J o hβ).X)
    (parU _ (D.hatFam J o hβ).X (D.hatFam J o hβ).r) := isScDomain_parU
  have h2 := IsScSmooth.comp hD hW (D.hatFam J o hβ).smooth
    ((((ScBanach.const (α.dom.nodes → ℂ)).prodFstOp (D.Vsp.prod D.Eu)).isScSmooth hD).scPair hD hf)
    fun p hp => (D.fillBase J o hβ).rad p hp
  exact (hf.sub hD h2).congr hD fun _ _ => rfl

lemma isScSmooth_complement_add (s : ℝ) :
    IsScSmooth (D.fillOpen J o hβ) fun p => fillComplement o hβ hU p + s • crossComplement o hβ hU S p :=
  IsScSmooth.add (D.fillBase J o hβ).r.isScDomain (isScSmooth_fillComplement o hβ hU)
    (IsScSmooth.const_smul (D.fillBase J o hβ).r.isScDomain (isScSmooth_crossComplement hβ hU S) s)

variable {s : ℝ} (hB : ∀ x v, B.map x v = v + s • S.map x v)

include hB in
/-- `[1 - ρ_a](f̂_J + c ĝ_S) = Θ(p) [1 - ρ_a] f̂_{J'}`. -/
theorem complement_add_eq {p : D.ParSp 0} (hp : p ∈ D.fillOpen J o hβ) :
    fillComplement o hβ hU p + s • crossComplement o hβ hU S p = fillChange hβ hU' hU B p (fillComplement (J := J') o hβ hU' p) := by
  have hd := fillOpen_subset o hβ hp
  have h1 : fillChange hβ hU' hU B p (fillComplement (J := J') o hβ hU' p) =
      fillChange hβ hU' hU B p (fill (J := J') hβ hU' p) -
        fillChange hβ hU' hU B p (D.hatRho J' o hβ p.1 (fill (J := J') hβ hU' p)) := map_sub _ _ _
  rw [h1, ← hatRho_fillChange o hβ hU' hU B hd, fillChange_fill hβ hU' hU B S hB hd, map_add, map_smul,
    fillComplement, crossComplement, smul_sub]
  abel

include hU' hB in
/-- **Proposition 4.12 for `f̂_J + c ĝ_S`**: at a point `q` of `O` the linearization of `[1 - ρ_a](f̂_J + c ĝ_S)` restricts to an
isomorphism of `ker Dr(q)` onto `ker ρ_a`. -/
theorem exists_crossComplement_equiv {q : D.ParSp 1} (hq : D.ParSp.toBase 1 q ∈ D.params o hβ) :
    ∃ Φ : LinearMap.ker (scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r q : D.ParSp 0 →ₗ[ℝ] D.ParSp 0) ≃L[ℝ]
        LinearMap.ker (D.hatRho J o hβ (D.ParSp.toBase 1 q).1 : D.Fu J 0 →ₗ[ℝ] D.Fu J 0),
      ∀ v, (Φ v : D.Fu J 0) = scDeriv (D.fillOpen J o hβ)
        (fun p => fillComplement o hβ hU p + s • crossComplement o hβ hU S p) q (v : D.ParSp 0) := by
  have hq' : D.ParSp.toBase 1 q ∈ D.fillOpen J o hβ := p1bg_mem_O_U (D.fillBase J o hβ) hq
  have hd := fillOpen_subset o hβ hq'
  obtain ⟨Φ₁, h₁⟩ := exists_fillComplement_equiv (J := J') o hβ hU' (q := q) hq'
  obtain ⟨Φ₂, h₂⟩ := exists_equiv_of_inverse_on (fillChange hβ hU' hU B (D.ParSp.toBase 1 q))
    (fillChange hβ hU hU' B.symm (D.ParSp.toBase 1 q))
    (K := LinearMap.ker (D.hatRho J' o hβ (D.ParSp.toBase 1 q).1 : D.Fu J' 0 →ₗ[ℝ] D.Fu J' 0))
    (K' := LinearMap.ker (D.hatRho J o hβ (D.ParSp.toBase 1 q).1 : D.Fu J 0 →ₗ[ℝ] D.Fu J 0))
    (fun ξ hξ => by
      refine LinearMap.mem_ker.2 ((hatRho_fillChange o hβ hU' hU B hd ξ).trans ?_)
      rw [show D.hatRho J' o hβ (D.ParSp.toBase 1 q).1 ξ = 0 from hξ, map_zero])
    (fun ξ hξ => by
      refine LinearMap.mem_ker.2 ((hatRho_fillChange o hβ hU hU' B.symm hd ξ).trans ?_)
      rw [show D.hatRho J o hβ (D.ParSp.toBase 1 q).1 ξ = 0 from hξ, map_zero])
    (fun ξ _ => fillChange_symm hβ hU' hU B hd ξ) fun ξ _ => fillChange_symm hβ hU hU' B.symm hd ξ
  refine ⟨Φ₁.trans Φ₂, fun v => ?_⟩
  have h0 : fillComplement (J := J') o hβ hU' (D.ParSp.toBase 1 q) = 0 := by
    rw [fillComplement, sub_eq_zero]; exact (UniformizingDomain.hatFam_fill (J := J') hU' hq).symm
  refine (h₂ _).trans ((congrArg _ (h₁ v)).trans ?_)
  exact ((isFibreMap_fillChange hβ hU' hU B (D.fillBase J o hβ).isOpen (fillOpen_subset o hβ)).scDeriv_mul_of_eq_zero
    (D.fillBase J o hβ).isOpen (isScSmooth_fillComplement (J := J') o hβ hU')
    (fun p hp => complement_add_eq hβ hU' hU B S hB hp) hq' h0 _).symm

end Fixed

lemma parLine_fst {α : StableMap om m 3 (δ 0)} {D : GoodData α} (x : D.ParSpT 0) : (D.parLine.proj 0 x).1 = x.1 := rfl

end GoodData

/-! ## 3. The section over `ℝ × O` -/

open GoodData GoodData.UniformizingDomain LiftedChart

namespace PathChart

variable {P : CayleyPath om} (A : PathChart m δ P)

/-- The retraction onto the set of the parameters `(a, (t, v), η)` with `(a, v, η)` in the retract of `K̂`. -/
abbrev arcBase : P1BgBase (A.D.parLine.lineSet (A.D.params A.o A.hβ)) (A.D.hatFam (P.J 0) A.o A.hβ) :=
  A.D.parLine.lineBase parLine_fst (A.D.fillBase (P.J 0) A.o A.hβ)

lemma isScSmooth_arcComplement :
    IsScSmooth A.arcBase.r.U fun y => A.arcFill y - A.D.hatRho (P.J 0) A.o A.hβ y.1 (A.arcFill y) := by
  have hD := A.arcBase.r.isScDomain
  have hf : IsScSmooth A.arcBase.r.U A.arcFill := A.isScSmooth_arcFill.of_subset hD fun y hy => fillOpen_subset A.o A.hβ hy
  have h2 := IsScSmooth.comp hD isScDomain_parU (A.D.hatFam (P.J 0) A.o A.hβ).smooth
    ((((ScBanach.const (A.α.dom.nodes → ℂ)).prodFstOp ((ScBanach.const (ℝ × A.D.family.𝔡.E)).prod A.D.Eu)).isScSmooth hD).scPair hD hf)
    fun p hp => A.arcBase.rad p hp
  exact (hf.sub hD h2).congr hD fun _ _ => rfl

lemma arcComplement_eq (y : A.D.ParSpT 0) : A.arcFill y - A.D.hatRho (P.J 0) A.o A.hβ y.1 (A.arcFill y) =
    fillComplement A.o A.hβ (A.short 0) (A.D.parLine.proj 0 y) +
      P.χ (A.D.parLine.coord y) • crossComplement A.o A.hβ (A.short 0) P.antiS (A.D.parLine.proj 0 y) := by
  have h : A.D.hatRho (P.J 0) A.o A.hβ y.1 (A.arcFill y) =
      A.D.hatRho (P.J 0) A.o A.hβ y.1 (fill A.hβ (A.short 0) (A.D.parLine.proj 0 y)) + P.χ (A.D.parLine.coord y) •
        A.D.hatRho (P.J 0) A.o A.hβ y.1 (crossFill A.hβ (A.short 0) P.antiS (A.D.parLine.proj 0 y)) :=
    (map_add _ _ _).trans (congrArg _ (map_smul _ _ _))
  rw [h, fillComplement, crossComplement, smul_sub]
  change _ + _ - _ = _
  abel_nf
  rfl

/-- **Proposition 4.12 for the family**: at a point of `ℝ × O` the linearization of `[1 - ρ_a] F`, `F = f̂_{J_0} + χ(t) ĝ_S`,
restricts to an isomorphism of the kernel of the linearization of the retraction onto `ker ρ_a`. -/
theorem exists_arcComplement_equiv {x : A.D.ParSpT 1} (hx : A.D.parLine.proj 0 (A.D.ParSpT.toBase 1 x) ∈ A.D.params A.o A.hβ) :
    ∃ Φ : LinearMap.ker (scDeriv A.arcBase.r.U A.arcBase.r x : A.D.ParSpT 0 →ₗ[ℝ] A.D.ParSpT 0) ≃L[ℝ]
        LinearMap.ker (A.D.hatRho (P.J 0) A.o A.hβ (A.D.ParSpT.toBase 1 x).1 : A.D.Fu (P.J 0) 0 →ₗ[ℝ] A.D.Fu (P.J 0) 0),
      ∀ v, (Φ v : A.D.Fu (P.J 0) 0) = scDeriv A.arcBase.r.U
        (fun y => A.arcFill y - A.D.hatRho (P.J 0) A.o A.hβ y.1 (A.arcFill y)) x (v : A.D.ParSpT 0) := by
  have e1 : A.D.ParSp.toBase 1 (A.D.parLine.proj 1 x) = A.D.parLine.proj 0 (A.D.ParSpT.toBase 1 x) := A.D.parLine.proj.toBase_comm 1 x
  have hx₁ : A.D.ParSp.toBase 1 (A.D.parLine.proj 1 x) ∈ A.D.params A.o A.hβ := by rw [e1]; exact hx
  have h := exists_crossComplement_equiv A.hβ (A.short (A.D.parLine.coord (A.D.ParSpT.toBase 1 x))) (A.short 0)
    (P.iso (A.D.parLine.coord (A.D.ParSpT.toBase 1 x)) 0) P.antiS (s := P.χ (A.D.parLine.coord (A.D.ParSpT.toBase 1 x)))
    (P.iso_map _) hx₁
  have hr : (A.D.ParSp.toBase 1 (A.D.parLine.proj 1 x)).1 = (A.D.ParSpT.toBase 1 x).1 := by rw [e1]; rfl
  rw [hr] at h
  exact A.D.parLine.exists_equiv_family parLine_fst (A.D.fillBase (P.J 0) A.o A.hβ)
    (isScSmooth_fillComplement A.o A.hβ (A.short 0)) (isScSmooth_crossComplement A.hβ (A.short 0) P.antiS)
    (isScSmooth_complement_add A.hβ (A.short 0) P.antiS) (P.smooth_χ.differentiable (by simp)) A.isScSmooth_arcComplement
    (fun y _ => A.arcComplement_eq y) (p1bg_mem_O_U (A.D.fillBase (P.J 0) A.o A.hβ) hx)
    (p1bg_mem_O_U (A.D.fillBase (P.J 0) A.o A.hβ) hx₁) h

/-- `ρ_a F = F` over `ℝ × O`. -/
lemma hatRho_arcFill {x : A.D.ParSpT 0} (hx : A.D.parLine.proj 0 x ∈ A.D.params A.o A.hβ) :
    A.D.hatRho (P.J 0) A.o A.hβ x.1 (A.arcFill x) = A.arcFill x :=
  (familyFill_mem_hatTotal A.hβ (A.short 0) P.antiS P.χ hx).2

/-- The filling property for the family. -/
lemma mem_of_hatRho_arcFill {x : A.D.ParSpT 0} (hx : A.D.parLine.proj 0 x ∈ A.D.fillDom)
    (h : A.D.hatRho (P.J 0) A.o A.hβ x.1 (A.arcFill x) = A.arcFill x) : A.D.parLine.proj 0 x ∈ A.D.params A.o A.hβ :=
  mem_params_of_fixed_add A.hβ (A.short _) (A.short 0) (P.iso (A.D.parLine.coord x) 0) P.antiS (P.iso_map _) hx h

/-- The set `ℝ × O`. -/
abbrev arcSet : Set (A.D.ParSpT 0) := A.D.parLine.lineSet A.V.dom

lemma isScRetract_arcSet : IsScRetract A.D.ParSpT (univ ×ˢ univ) A.arcSet :=
  A.D.parLine.isScRetract_lineSet parLine_fst (A.V.bundleBase (P.J 0))

/-- The point `(0, 0)` of `ℝ × O`. -/
def arcPt : A.arcSet := ⟨0, by change A.D.parLine.proj 0 0 ∈ A.V.dom; rw [map_zero]; exact A.V.zero_mem_dom⟩

instance (x : ULift.{1} A.arcSet) : AddCommGroup (p1bgP (O := A.arcSet) (A.V.formFam (P.J 0)) ⁻¹' {x}) :=
  p1bgFibAddCommGroup (O := A.arcSet) (A.V.formFam (P.J 0)) x

instance (x : ULift.{1} A.arcSet) : Module ℝ (p1bgP (O := A.arcSet) (A.V.formFam (P.J 0)) ⁻¹' {x}) :=
  p1bgFibModule (O := A.arcSet) (A.V.formFam (P.J 0)) x

/-- The strong bundle over `ℝ × O`, in the coordinates `(a, (t, v), η)`. -/
abbrev arcBundle := p1bgBundle A.isScRetract_arcSet A.arcPt (A.D.parLine.lineBase parLine_fst (A.V.bundleBase (P.J 0)))

lemma arcFill_fixed : ∀ x ∈ A.arcSet, (A.V.formFam (P.J 0)).P x.1 0 (A.arcFill x) = A.arcFill x :=
  fun _ hx => A.hatRho_arcFill hx.1

/-- The preimage of the open set which cuts out `O`. -/
lemma isOpen_arcW : IsOpen (A.D.parLine.proj 0 ⁻¹' A.V.W) := A.V.isOpen.preimage (A.D.parLine.proj 0).continuous

/-- **Proposition 4.7** for the section `x ↦ (x, F(x))` over `ℝ × O`. -/
theorem prop_4_7_arcSection : Prop_4_7_section A.arcBundle (p1bgSec A.arcFill_fixed) := by
  have h47 : Prop_4_7 (A.arcBase.interOpen A.isOpen_arcW).r.U A.arcFill :=
    Prop_4_7.of_subset (A.arcBase.interOpen A.isOpen_arcW).r.isScDomain
      (show (A.arcBase.interOpen A.isOpen_arcW).r.U ⊆ A.arcOpen ∩ A.D.parLine.proj 0 ⁻¹' A.V.W from fun _ hy => ⟨hy.1.1, hy.2⟩)
      (A.prop_4_7_arcFill A.isOpen_arcW)
  exact prop_4_7_section_of_subset A.isScRetract_arcSet A.arcPt (A.arcBase.interOpen A.isOpen_arcW) A.isScRetract_arcSet A.arcPt
    (A.D.parLine.lineBase parLine_fst (A.V.bundleBase (P.J 0))) isOpen_univ (inter_univ _).symm _ _
    (p1bg_prop_4_7_section A.isScRetract_arcSet A.arcPt _ A.arcFill_fixed h47)

variable (hE : A.FamilyEstimates)

include hE in
/-- **Proposition 4.8** at the smooth points of `ℝ × O`. -/
theorem chartProps_arcSection {e : A.D.ParSpT 0} (he : e ∈ A.D.ParSpT.smooth) (heO : e ∈ A.arcSet) :
    ChartProps (B := A.arcBundle) (p1bgSec A.arcFill_fixed) (ULift.up ⟨e, heO⟩) := by
  have heU : A.D.parLine.proj 0 e ∈ A.D.fillOpen (P.J 0) A.o A.hβ := p1bg_mem_O_U (A.D.fillBase (P.J 0) A.o A.hβ) heO.1
  obtain ⟨N, hN, heN, hNs, hf, hest⟩ := hE e heU heO.2
  have hb : A.D.ParSpT.toBase 1 (ncMap_lift he 1) = e := ncMap_toBase_lift he 1
  have hker := A.exists_arcComplement_equiv (x := ncMap_lift he 1) (by rw [hb]; exact heO.1)
  rw [hb] at hker
  have h47 : Prop_4_7 N A.arcFill := (A.prop_4_7_arcFill hN).of_subset (relOpen_of_isOpen hN).isScDomain
    (show N ⊆ A.arcOpen ∩ N from fun y hy => ⟨hNs hy, hy⟩)
  exact chartProps_of_filledEstimates (O := A.D.parLine.lineSet (A.D.params A.o A.hβ))
    (A.D.parLine.isScRetract_lineSet parLine_fst (A.D.fillBase (P.J 0) A.o A.hβ)) A.arcBase
    (A.isScSmooth_arcFill.of_subset A.arcBase.r.isScDomain fun y hy => fillOpen_subset A.o A.hβ hy) heO.1 he
    (fun y hy hP => p1bg_r_eq_self _ (A.mem_of_hatRho_arcFill (fillOpen_subset A.o A.hβ hy) hP))
    hker hN heN hNs h47 (isScSplitting_par₂ _ _ _) (hest e he heN) (fun K _ hK => exists_splitting_of_le_smooth K hK)
    A.isScRetract_arcSet A.arcPt (A.D.parLine.lineBase parLine_fst (A.V.bundleBase (P.J 0))) A.isOpen_arcW rfl _ heO

/-- The value of the section `s(t, q)` is `F(t, q)`. -/
theorem pathVal_down (t : ℝ) (q : A.V.Space) : (A.pathVal t q).1.down = A.pathFill t q.down.1 := by
  have h := A.fillChange_fill_eq_pathFill t (mem_fillDom ⟨q.down.1, q.down.2.1⟩)
  exact (fillChange_eq_fibreChange A.hT (A.short t) (A.short 0) (P.iso t 0) (par q)
    (A.V.fibreRead (P.J t) q ((A.at t).crVal q))).symm.trans h

/-- The section over `ℝ × O` in the coordinates of the total space. -/
theorem lift_pathVal_down (t : ℝ) (q : A.V.Space) :
    ((A.V.bundleData (P.J 0)).lift q (A.pathVal t q) : A.V.Total (P.J 0)).down.1.2 = A.pathFill t q.down.1 :=
  (congrArg ULift.down ((A.V.bundleData (P.J 0)).ι_lift q (A.pathVal t q))).trans (A.pathVal_down t q)

lemma pathFill_eq_joinOp (z : (Fin 1 → ℝ) × A.V.Space) :
    A.pathFill (z.1 0) z.2.down.1 = A.arcFill (A.D.parLine.joinOp 0 (z.1, z.2.down.1)) := by
  rw [arcFill_eq_pathFill, A.D.parLine.coord_joinOp, A.D.parLine.proj_joinOp]

/-- The section `(t, q) ↦ s(t, q)` as a map into the total space over `O`. -/
def arcMap (z : (Fin 1 → ℝ) × ULift.{1} A.V.dom) : P1bgY (O := A.V.dom) (A.V.formFam (P.J 0)) :=
  (A.V.bundleData (P.J 0)).lift z.2 (A.pathVal (z.1 0) z.2)

lemma p_arcMap (z : (Fin 1 → ℝ) × ULift.{1} A.V.dom) : p1bgP (A.V.formFam (P.J 0)) (A.arcMap z) = z.2 :=
  (A.V.bundleData (P.J 0)).p_lift z.2 _

lemma arcMap_down (z : (Fin 1 → ℝ) × ULift.{1} A.V.dom) :
    (A.arcMap z).down.1.2 = A.arcFill (A.D.parLine.joinOp 0 (z.1, z.2.down.1)) :=
  (A.lift_pathVal_down (z.1 0) z.2).trans (A.pathFill_eq_joinOp z)

section Product

variable [ParacompactSpace ((Fin 1 → ℝ) × ULift.{1} A.V.dom)]
  [ParacompactSpace (pullbackSpace (p1bgP (O := A.V.dom) (A.V.formFam (P.J 0)))
    (Prod.snd : (Fin 1 → ℝ) × ULift.{1} A.V.dom → ULift.{1} A.V.dom))]

/-- **Proposition 4.7** for the section `(t, q) ↦ s(t, q)` over `ℝ × O`. -/
theorem prop_4_7_arc :
    Prop_4_7_section (ParameterLine.linePull (A.V.bundleBase (P.J 0)) A.V.isScRetract ⟨0, A.V.zero_mem_dom⟩)
      (pullbackLift (Prod.snd : (Fin 1 → ℝ) × ULift.{1} A.V.dom → ULift.{1} A.V.dom) A.arcMap A.p_arcMap) :=
  A.D.parLine.prop_4_7_section_of_line parLine_fst (A.V.bundleBase (P.J 0)) A.V.isScRetract ⟨0, A.V.zero_mem_dom⟩
    A.isScRetract_arcSet A.arcPt (A.D.parLine.lineBase parLine_fst (A.V.bundleBase (P.J 0))) A.arcFill_fixed A.p_arcMap A.arcMap_down
    A.prop_4_7_arcSection

include hE in
/-- **Proposition 4.8** for the section `(t, q) ↦ s(t, q)` at the points `(t, q)` with `q` smooth. -/
theorem chartProps_arc {z : (Fin 1 → ℝ) × ULift.{1} A.V.dom} (hz : z.2.down.1 ∈ A.D.ParSp.smooth) :
    ChartProps (B := ParameterLine.linePull (A.V.bundleBase (P.J 0)) A.V.isScRetract ⟨0, A.V.zero_mem_dom⟩)
      (pullbackLift (Prod.snd : (Fin 1 → ℝ) × ULift.{1} A.V.dom → ULift.{1} A.V.dom) A.arcMap A.p_arcMap) z := by
  have hz2 : A.D.parLine.joinOp 0 (z.1, z.2.down.1) ∈ A.D.ParSpT.smooth := by
    refine A.D.ParSpT.mem_smooth_iff.2 fun n => ?_
    obtain ⟨y, hy⟩ := A.D.ParSp.mem_smooth_iff.1 hz n
    exact ⟨A.D.parLine.joinOp n (z.1, y), (A.D.parLine.joinOp.toBase_comm n _).trans (congrArg _ (by
      rw [ScBanach.prod_toBase]; exact Prod.ext (ScBanach.const_toBase _ n _) hy))⟩
  exact A.D.parLine.chartProps_of_line parLine_fst (A.V.bundleBase (P.J 0)) A.V.isScRetract ⟨0, A.V.zero_mem_dom⟩
    A.isScRetract_arcSet A.arcPt (A.D.parLine.lineBase parLine_fst (A.V.bundleBase (P.J 0))) A.arcFill_fixed A.p_arcMap A.arcMap_down z
    (A.chartProps_arcSection hE hz2 _)

end Product

section Uniformizer

variable [h1 : ParacompactSpace ((Fin 1 → ℝ) × (uniformizer A.V).O)]
  [h2 : ParacompactSpace (pullbackSpace (A.V.bundleData (P.J 0)).p
    (Prod.snd : (Fin 1 → ℝ) × (uniformizer A.V).O → (uniformizer A.V).O))]

/-- Proposition 4.7 in the notation of the uniformizer. -/
theorem prop_4_7_arc_unif :
    Prop_4_7_section ((A.V.bundleData (P.J 0)).B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) (uniformizer A.V).P))
      (pullbackLift (Prod.snd : (Fin 1 → ℝ) × (uniformizer A.V).O → (uniformizer A.V).O)
        (fun z => (A.V.bundleData (P.J 0)).lift z.2 (A.pathVal (z.1 0) z.2)) fun z => (A.V.bundleData (P.J 0)).p_lift z.2 _) :=
  @prop_4_7_arc _ _ _ _ _ _ _ _ _ _ _ _ _ A h1 h2

include hE in
/-- Proposition 4.8 in the notation of the uniformizer. -/
theorem chartProps_arc_unif (z : (Fin 1 → ℝ) × (uniformizer A.V).O)
    (hz : z ∈ ((rnPolyfold 1).prod (uniformizer A.V).P).smoothSet) :
    ChartProps (B := (A.V.bundleData (P.J 0)).B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) (uniformizer A.V).P))
      (pullbackLift (Prod.snd : (Fin 1 → ℝ) × (uniformizer A.V).O → (uniformizer A.V).O)
        (fun z => (A.V.bundleData (P.J 0)).lift z.2 (A.pathVal (z.1 0) z.2)) fun z => (A.V.bundleData (P.J 0)).p_lift z.2 _) z := by
  have h3 := prod_rn_mem_smoothSet_iff.1 hz
  have h4 := (MPolyfold.mem_smoothSet_iff ((saUPolyR A.V.isScRetract ⟨0, A.V.zero_mem_dom⟩).isChart_of_mem
    (mem_singleton _)) (mem_univ _)).1 h3
  exact @chartProps_arc _ _ _ _ _ _ _ _ _ _ _ _ _ A hE h1 h2 z h4

end Uniformizer

end PathChart

/-- **The sections `s_i` over `ℝ × O_i` are tame sc-Fredholm sections**, if the filled sections of the path satisfy Propositions 4.23
and 4.25. -/
theorem pathSectionsFredholm_of_familyEstimates [Nontrivial E] {κ : Type} {P : CayleyPath om} (B : κ → PathChart m δ P)
    (hE : ∀ i, (B i).FamilyEstimates) : PathSectionsFredholm B := by
  refine pathSectionsFredholm_of_chartProps B (fun i => ?_) fun i => ?_
  · have h1 := MPolyfold.paracompactSpace_prod (rnPolyfold 1) ((B i).at 0).unif.P
    have h2 := ((B i).at 0).data.B.paracompactSpace_pullback ((rnPolyfold 1).prod ((B i).at 0).unif.P)
      (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
    exact @PathChart.prop_4_7_arc_unif _ _ _ _ _ _ _ _ _ _ _ _ _ (B i) h1 h2
  · have h1 := MPolyfold.paracompactSpace_prod (rnPolyfold 1) ((B i).at 0).unif.P
    have h2 := ((B i).at 0).data.B.paracompactSpace_pullback ((rnPolyfold 1).prod ((B i).at 0).unif.P)
      (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
    exact @PathChart.chartProps_arc_unif _ _ _ _ _ _ _ _ _ _ _ _ _ (B i) (hE i) h1 h2

end GWMemoir.General
