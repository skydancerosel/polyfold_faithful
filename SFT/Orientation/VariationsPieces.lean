import SFT.Orientation.VariationsFam
import SFT.Orientation.VariationsSum
import SFT.Orientation.FloorPull

/-!
# The variations of the glued building from those at the building, for all pieces

Sources: J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3; H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1.

A building has several pieces `Y c`, and the isomorphisms of the glued pieces with the pieces of `Ψ'` are given piece by piece. Here they are put together.

* `NeckSpace o₀`, `neckVarN`: the variations `(dR + i dϑ, e)` of a glued surface, as a normed space over `ℂ`.
* `surfZero`, `mk_surfZero`: a chart whose centre has no nodes: the variations at the centre are those of the deformation.
* `DomainVar.pullSigma e 𝒱`: variations of the pieces as variations of a surface which is isomorphic to their disjoint union; `DomainVar.mk_eq_of_pieces`: a class is determined by its restrictions to the pieces.
* `gluedVar`: the variations `(ż, ė)` of all glued pieces as variations at `Ψ'`, for all marked points of the building (`gluedZ`). **`rot_gluedVar`**: their complex structure is the multiplication by `i`.
* **`proj_gluedVar`**: for the marked points of `Ψ'` the class of `(ż, ė)` is the one of the variation `v'` of the chart at `Ψ'` with `v'_{e(c)} = D(parFun c)(0) (ż_c, ė_c)`. With `hasFDerivWithinAt_par` this is the derivative of the parameter at `Ψ'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold

noncomputable section

namespace SFT.Orientation

/-! ## 0. The variations of a glued surface -/

section Renorm

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [a : NormedAddCommGroup V] [n : NormedSpace ℝ V]

/-- The same variations, with the addition and the scalars of the normed space `V`. -/
def _root_.SFT.DomainVar.renorm {i : AddCommGroup V} {m : @Module ℝ V _ i.toAddCommMonoid} (hi : i = a.toAddCommGroup) (hm : HEq m n.toModule) (𝒱 : @DomainVar M _ _ _ k Z V i m) : DomainVar k Z V := by
  subst hi; obtain rfl := eq_of_heq hm; exact 𝒱

theorem _root_.SFT.DomainVar.renorm_A {i : AddCommGroup V} {m : @Module ℝ V _ i.toAddCommMonoid} (hi : i = a.toAddCommGroup) (hm : HEq m n.toModule) (𝒱 : @DomainVar M _ _ _ k Z V i m) (v : V) : (DomainVar.renorm hi hm 𝒱).A v = 𝒱.A v := by
  subst hi; obtain rfl := eq_of_heq hm; rfl

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O) (hF : IsUniformizing .exponential F)

/-- **The parameters `(dR + i dϑ, e)`** of the variations of a glued surface. -/
def NeckSpace (o₀ : F.O) : Type := F.Npar o₀ × F.𝔡.E

instance : NormedAddCommGroup (NeckSpace o₀) := inferInstanceAs (NormedAddCommGroup (F.Npar o₀ × F.𝔡.E))
instance : NormedSpace ℂ (NeckSpace o₀) := inferInstanceAs (NormedSpace ℂ (F.Npar o₀ × F.𝔡.E))
instance : NormedSpace ℝ (NeckSpace o₀) := inferInstanceAs (NormedSpace ℝ (F.Npar o₀ × F.𝔡.E))
instance : FiniteDimensional ℝ (NeckSpace o₀) := inferInstanceAs (FiniteDimensional ℝ (F.Npar o₀ × F.𝔡.E))

/-- `neckVar`, with the addition and the scalars of the normed space `NeckSpace`. -/
def neckVarN : DomainVar (F.surf .exponential o₀).X.j (F.surf .exponential o₀).Z (NeckSpace o₀) := DomainVar.renorm (V := NeckSpace o₀) rfl HEq.rfl (neckVar o₀ hF)

theorem neckVarN_A (w : NeckSpace o₀) : (neckVarN o₀ hF).A w = (neckVar o₀ hF).A w := DomainVar.renorm_A rfl HEq.rfl (neckVar o₀ hF) w

/-- **Its complex structure is the multiplication by `i`.** -/
theorem neckVarN_rot (h𝔡 : F.𝔡.IsStronglyComplex) (w : NeckSpace o₀) : (neckVarN o₀ hF).rot w = Complex.I • w := by
  refine (neckVarN o₀ hF).cls.injective ?_
  rw [DomainVar.cls_rot, DomainVar.cls_apply, DomainVar.cls_apply, ← DomainVar.mk_smul, neckVarN_A, neckVarN_A]
  refine congrArg _ (Omega01.ext fun x v => ?_)
  have h1 := congrArg (fun A : Omega01 (neckJ o₀ 0) => A.val x v) (KSfield_neckJ_smul_I o₀ h𝔡 w)
  have h2 : (neckJ o₀ 0).J x = (F.surf .exponential o₀).X.j.J x := by rw [neckJ_zero]
  rw [Omega01.smul_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add, h2] at h1
  rw [Omega01.smul_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
  have e1 := neckVar_val o₀ hF w x
  have e2 := neckVar_val o₀ hF (Complex.I • w : NeckSpace o₀) x
  exact (congrArg (fun T : E2 →L[ℝ] E2 => (F.surf .exponential o₀).X.j.J x (T v)) e1).trans (h1.symm.trans (congrArg (fun T : E2 →L[ℝ] E2 => T v) e2).symm)

end Renorm

/-! ## 1. A chart whose centre has no nodes -/

section Zero

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α}

/-- **The members of a surface without nodes** are the surface with the structures `j(v)`: the projection is an isomorphism. -/
def memberIso [IsEmpty α.X.nodes] (o : F.O) : (withJ α.X (F.𝔡.j o.1.2)).Iso (F.surf .exponential o).X where
  φ := (F.𝒟.plumb (F.c .exponential o)).projDiffeo (eq_univ_of_forall fun _ x _ => isEmptyElim (nodeOf x)) fun _ _ ⟨x, _⟩ => isEmptyElim (nodeOf x)
  holo p := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact F.proj_holo .exponential o (p := p) (fun x _ => isEmptyElim (nodeOf x)) v
  marked i := i.elim0
  nodes := by
    ext e
    constructor
    · rintro ⟨q, hq, -⟩; exact isEmptyElim (⟨q, hq⟩ : α.X.nodes)
    · rintro ⟨x, -, -⟩; exact isEmptyElim (nodeOf x)

lemma memberIso_apply [IsEmpty α.X.nodes] (o : F.O) (p : α.X.S) : (memberIso o).φ p = F.𝒟.proj (F.c .exponential o) p := rfl

/-- The member with the parameter `0`, as the surface at the centre. -/
def surfZero {o : F.O} (h : o = 0) : (F.surf .exponential o).X.Iso α.X := ((surfCast (F := F) h).trans (F.isoZero .exponential).symm).1

/-- **`surfZero` near the centre**: it is an isomorphism `(α_0, j*(0, v)) → (α, j(v))` for all small `v`. -/
theorem eventually_surfZero_iso [IsEmpty α.X.nodes] {o : F.O} (h : o = 0) : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), ∃ Φ : (withJ (F.surf .exponential o).X (neckJ o ((0 : F.Npar o), v))).Iso (withJ α.X (F.𝔡.j v)), ∀ ζ, Φ.φ ζ = (surfZero h).φ ζ := by
  subst h
  let ι : F.𝔡.E →L[ℝ] F.Npar (0 : F.O) × F.𝔡.E := ContinuousLinearMap.inr ℝ _ _
  have hne : ∀ x : nodalPts α.X, False := fun x => isEmptyElim (nodeOf x)
  have hψ : ∀ p : α.X.S, (surfZero (F := F) (o := 0) rfl).φ (F.𝒟.proj (F.c .exponential 0) p) = p := fun p => (F.isoZero .exponential).1.φ.symm_apply_apply p
  have hN : NeckAlong (F := F) 0 (fun w : F.𝔡.E => neckO 0 (ι w)) ι := by
    refine ⟨ι.contDiff.contDiffAt, map_zero ι, ?_⟩
    have h1 : Tendsto ι (𝓝 0) (𝓝 0) := by simpa only [map_zero] using ι.continuous.tendsto 0
    exact h1.eventually (eventually_neckO 0)
  filter_upwards [hN.exists_iso, hN.eq] with w ⟨⟨Φ, hΦ⟩, h1⟩ h2
  have key : ∀ (o : F.O) (k : AlmostComplexStructure E2 α.X.S), k = F.𝔡.j o.1.2 → ∀ Φ : (withJ (F.surf .exponential 0).X (neckJ 0 (ι w))).Iso (F.surf .exponential o).X, (∀ p, Φ.φ (F.𝒟.proj (F.c .exponential 0) p) = F.𝒟.proj (F.c .exponential o) p) →
      ∃ Φ' : (withJ (F.surf .exponential 0).X (neckJ 0 (ι w))).Iso (withJ α.X k), ∀ ζ, Φ'.φ ζ = (surfZero (F := F) (o := 0) rfl).φ ζ := by
    rintro o _ rfl Φ h
    refine ⟨Φ.trans (memberIso o).symm, fun ζ => ?_⟩
    obtain ⟨p, -, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential 0)) ζ
    refine (congrArg (memberIso o).φ.symm (h p)).trans ?_
    exact ((memberIso o).φ.symm_apply_apply p).trans (hψ p).symm
  refine key (neckO 0 (ι w)) _ ?_ Φ fun p => (hΦ _).trans (h1 p fun x => (hne x).elim)
  rw [h2]
  exact congrArg F.𝔡.j (zero_add w).symm

/-- **The variations at the centre**: if `α` has no nodes, the variation `(0, v)` of the member `α_0` is the variation `v` of `α`. -/
theorem mk_surfZero [IsEmpty α.X.nodes] (hF : IsUniformizing .exponential F) {A : F.𝔡.E → Omega01 α.X.j} (hA : ∀ v x, (A v).val x = fderiv ℝ (fun w => (F.𝔡.j w).J x) 0 v) {o : F.O} (h : o = 0)
    (hZ : MapsTo (surfZero h).φ.symm α.Z (F.surf .exponential o).Z) (v : F.𝔡.E) :
    H1.mk α.X.j α.Z (A v) = H1.map (surfZero h).holo hZ (H1.mk _ (F.surf .exponential o).Z ((neckVar o hF).A (0, v))) := by
  subst h
  let ι : F.𝔡.E →L[ℝ] F.Npar (0 : F.O) × F.𝔡.E := ContinuousLinearMap.inr ℝ _ _
  have hk : SmoothJ (fun w => neckJ (F := F) 0 (ι w)) 0 := SmoothFamilyAt.comp (A := fun v => (neckJ (F := F) 0 v).J) (by rw [map_zero]; exact smoothJ_neckJ 0) ι.contDiff.contDiffAt
  refine mk_transition (Y := (F.surf .exponential 0).X) (Y' := α.X) (A := fun v => (neckVar (0 : F.O) hF).A (ι v)) (A' := A) (k := fun w => neckJ 0 (ι w)) (k' := F.𝔡.j) (ν := fun w => w) (g := fun _ p => (surfZero (F := F) (o := 0) rfl).φ p)
    (MarkedSurface.finite_Z (F.admissible hF.adm .exponential 0)) hk (F.smoothJ 0) (by beta_reduce; rw [map_zero]; exact neckJ_zero 0) F.𝔡.j_zero (fun v x => ?_) hA contDiffAt_id rfl (surfZero rfl) hZ ?_ (fun _ => rfl)
    (Eventually.of_forall fun _ _ _ _ => rfl) (fun p _ => (surfZero (F := F) (o := 0) rfl).φ.contMDiff.contMDiffAt.comp ((0 : F.𝔡.E), p) contMDiffAt_snd) v |>.symm.trans ?_ |>.symm
  · have h1 : HasFDerivAt (fun w => (neckJ (F := F) 0 w).J x) (fderiv ℝ (fun w => (neckJ (F := F) 0 w).J x) 0) (ι 0) := by
      rw [map_zero]; exact ((SmoothFamilyAt.contDiffAt (smoothJ_neckJ 0) x).differentiableAt (by simp)).hasFDerivAt
    rw [neckVar_val]
    exact congrArg (fun T : F.𝔡.E →L[ℝ] E2 →L[ℝ] E2 => T v) (h1.comp 0 ι.hasFDerivAt).fderiv.symm
  · exact eventually_surfZero_iso rfl
  · exact congrArg (H1.mk α.X.j α.Z) (congrArg A (congrArg (fun T : F.𝔡.E →L[ℝ] F.𝔡.E => T v) (fderiv_fun_id (𝕜 := ℝ) (x := (0 : F.𝔡.E)))))

end Zero

end SFT.Orientation

namespace SFT

open SFT.Orientation

/-! ## 2. Classes on a disjoint union -/

section Union

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {Z : ∀ c, Set (Y c).S} {V : I → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module ℝ (V c)]

/-- Two forms on a disjoint union have the same class if their restrictions to the pieces have the same classes. -/
theorem DomainVar.mk_eq_of_pieces (𝒱 : ∀ c, DomainVar (Y c).j (Z c) (V c)) {A B : Omega01 (NodedSurface.sigma Y).j} (h : ∀ c, H1.mk (Y c).j (Z c) ((HolEmb.mkSigma Y c).pullΩ A) = H1.mk (Y c).j (Z c) ((HolEmb.mkSigma Y c).pullΩ B)) :
    H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} A = H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} B := by
  obtain ⟨v, hv⟩ := (DomainVar.sigma 𝒱).bij.2 (H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} A)
  obtain ⟨w, hw⟩ := (DomainVar.sigma 𝒱).bij.2 (H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} B)
  have key : ∀ {v : ∀ c, V c} {A : Omega01 (NodedSurface.sigma Y).j}, H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} ((DomainVar.sigma 𝒱).A v) = H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} A →
      ∀ c, H1.mk (Y c).j (Z c) ((𝒱 c).A (v c)) = H1.mk (Y c).j (Z c) ((HolEmb.mkSigma Y c).pullΩ A) := fun {v A} e c => by
    have hne : Nonempty (NodedSurface.sigma Y).S := ⟨⟨c, (Y c).nonempty.some⟩⟩
    have hm : MapsTo (HolEmb.mkSigma Y c).f (Z c) {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1} := fun x hx => hx
    have h1 := congrArg (HolEmb.pullH (X := (NodedSurface.sigma Y).conn) (HolEmb.mkSigma Y c) hm) e
    exact (congrArg (H1.mk (Y c).j (Z c)) (DomainVar.pull_sumΩ (fun c => (𝒱 c).A (v c)) c)).symm.trans h1
  have e : v = w := funext fun c => (𝒱 c).bij.1 ((key hv c).trans ((h c).trans (key hw c).symm))
  exact hv.symm.trans ((congrArg (fun v => H1.mk (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} ((DomainVar.sigma 𝒱).A v)) e).trans hw)

variable {V : I → Type} [∀ c, NormedAddCommGroup (V c)] [∀ c, NormedSpace ℝ (V c)] [∀ c, FiniteDimensional ℝ (V c)] {X : NodedSurface} [Nonempty X.S] [Nonempty (NodedSurface.sigma Y).S] (e : X.Iso (NodedSurface.sigma Y))
    (𝒱 : ∀ c, DomainVar (Y c).j (Z c) (V c))

/-- The variations of the pieces of a disjoint union, as variations of an isomorphic surface. -/
def DomainVar.pullSigma : DomainVar X.j (e.φ ⁻¹' {x | x.2 ∈ Z x.1}) (∀ c, V c) := (DomainVar.sigma 𝒱).pull e

/-- Their complex structure is the one of the pieces. -/
theorem DomainVar.rot_pullSigma (j : ∀ c, V c → V c) (hj : ∀ c w, (𝒱 c).rot w = j c w) (w : ∀ c, V c) (c : I) : (DomainVar.pullSigma e 𝒱).rot w c = j c (w c) := by
  rw [DomainVar.pullSigma, DomainVar.rot_pull, rot_sigma, hj]

/-- Their restrictions to a piece. -/
theorem DomainVar.pullΩ_pullSigma {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} (r : HolEmb k X.j) (c : I) (r' : HolEmb k (Y c).j) (h : ∀ y, e.φ (r.f y) = (⟨c, r'.f y⟩ : (NodedSurface.sigma Y).S)) (w : ∀ c, V c) :
    r.pullΩ ((DomainVar.pullSigma e 𝒱).A w) = r'.pullΩ ((𝒱 c).A (w c)) := by
  have e1 : (HolEmb.mkSigma Y c).pullΩ ((DomainVar.sigma 𝒱).A w) = (𝒱 c).A (w c) := DomainVar.pull_sumΩ (fun c => (𝒱 c).A (w c)) c
  rw [← e1, ← HolEmb.pullΩ_comp]
  change r.pullΩ ((isoHol e).pullΩ ((DomainVar.sigma 𝒱).A w)) = _
  rw [← HolEmb.pullΩ_comp]
  exact HolEmb.pullΩ_congr h _

end Union

/-! ## 3. All pieces -/

namespace BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0} {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S)

/-- The variations of the domain of the glued building with the parameter `p₀`: `(z, e)` on every piece, for all marked points of the building. -/
abbrev NeckVars (𝓕 : BuildingFamily B P F₀) (p₀ : (𝓕.PSp N hB) 0) : Type := ∀ c, NeckSpace (𝓕.parO p₀ c)

/-- The surface of `p₀` and the domain of the chart at `Ψ'`, if `Ψ'` is its centre. -/
def pieceIso (hc : ∀ c, 𝓕'.parO p₀' c = 0) (c : I) : ((𝓕.T.F c).surf .exponential (𝓕.parO p₀ c)).X.Iso (Y' (D.e c)) := (D.χ c).trans (surfZero (F := 𝓕'.T.F (D.e c)) (hc (D.e c)))

/-- All pieces together. -/
def domIso (hc : ∀ c, 𝓕'.parO p₀' c = 0) : (NodedSurface.sigma fun c => ((𝓕.T.F c).surf .exponential (𝓕.parO p₀ c)).X).Iso (NodedSurface.sigma Y') := NodedSurface.sigmaIso D.e (pieceIso D hc)

lemma domIso_apply (hc : ∀ c, 𝓕'.parO p₀' c = 0) (c : I) (ζ) : (domIso D hc).φ ⟨c, ζ⟩ = ⟨D.e c, (pieceIso D hc c).φ ζ⟩ := rfl

lemma domIso_symm_apply (hc : ∀ c, 𝓕'.parO p₀' c = 0) (c : I) (y : (Y' (D.e c)).S) : (domIso D hc).φ.symm ⟨D.e c, y⟩ = ⟨c, (pieceIso D hc c).φ.symm y⟩ := by
  refine (domIso D hc).φ.toEquiv.symm_apply_eq.2 ?_
  exact (congrArg (Sigma.mk (β := fun c => (Y' c).S) (D.e c)) ((pieceIso D hc c).φ.apply_symm_apply y)).symm

/-- The marked points of the building, on the domain of `Ψ'`. -/
def gluedZ (hc : ∀ c, 𝓕'.parO p₀' c = 0) : Set (NodedSurface.sigma Y').S := (domIso D hc).symm.φ ⁻¹' {x | x.2 ∈ ((𝓕.T.F x.1).surf .exponential (𝓕.parO p₀ x.1)).Z}

variable [Nonempty (NodedSurface.sigma Y').S] [Nonempty (NodedSurface.sigma fun c => ((𝓕.T.F c).surf .exponential (𝓕.parO p₀ c)).X).S]

/-- **The variations of the necks and of the pieces as variations at `Ψ'`**, for all marked points of the building. -/
def gluedVar (hc : ∀ c, 𝓕'.parO p₀' c = 0) : DomainVar (NodedSurface.sigma Y').j (gluedZ D hc) (NeckVars 𝓕 p₀) :=
  DomainVar.pullSigma (domIso D hc).symm (fun c => neckVarN (𝓕.parO p₀ c) (𝓕.T.isUniformizing c))

/-- **Its complex structure is the multiplication by `i`** on `dR + i dϑ` and on the variations of the pieces. -/
theorem rot_gluedVar (hc : ∀ c, 𝓕'.parO p₀' c = 0) (h𝔡 : ∀ c, (𝓕.T.F c).𝔡.IsStronglyComplex) (w : NeckVars 𝓕 p₀) (c : I) : (gluedVar D hc).rot w c = Complex.I • w c := by
  rw [gluedVar]
  exact DomainVar.rot_pullSigma (domIso D hc).symm (fun c => neckVarN (𝓕.parO p₀ c) (𝓕.T.isUniformizing c)) (fun c w => Complex.I • w) (fun c w => neckVarN_rot (𝓕.parO p₀ c) (𝓕.T.isUniformizing c) (h𝔡 c) w) w c

/-- **The variation at the glued building, for all pieces.** Let `Ψ'` be the centre of its chart, without nodes, and `v'` the variation of the chart at `Ψ'` with `v'_{e(c)} = D(parFun c)(0) w_c`. Its class is the one of `w = (ż, ė)`, for the marked points of `Ψ'`. -/
theorem proj_gluedVar [∀ c, Fintype (markedPieces B' P' c).marks] [∀ c, IsEmpty (markedPieces B' P' c).X.nodes] (hc : ∀ c, 𝓕'.parO p₀' c = 0) (hy : ∀ c i x, D.y c i ∉ (𝓕.T.F c).𝒟.cdisk x 1) (w : NeckVars 𝓕 p₀) {v' : 𝓕'.DefPar}
    (hv : ∀ c, v' (D.e c) = fderiv ℝ (parFun D c) 0 (w c)) : DomainVar.proj 𝓕'.domainVar (gluedVar D hc) w = v' := by
  refine 𝓕'.domainVar.cls.injective ((DomainVar.cls_proj _ _ _).trans (DomainVar.mk_eq_of_pieces 𝓕'.pieceVar fun c' => ?_))
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  have h1 : (HolEmb.mkSigma Y' (D.e c)).pullΩ (𝓕'.domainVar.A v') = (𝓕'.pieceVar (D.e c)).A (v' (D.e c)) := DomainVar.pull_sumΩ (fun c => (𝓕'.pieceVar c).A (v' c)) (D.e c)
  rw [h1, hv]
  let o' := 𝓕'.parO p₀' (D.e c)
  have hZ : MapsTo (surfZero (F := 𝓕'.T.F (D.e c)) (hc (D.e c))).φ.symm (markedPieces B' P' (D.e c)).Z ((𝓕'.T.F (D.e c)).surf .exponential o').Z := by
    have key : ∀ (o : (𝓕'.T.F (D.e c)).O) (h : o = 0), MapsTo (surfZero (F := 𝓕'.T.F (D.e c)) h).φ.symm (markedPieces B' P' (D.e c)).Z ((𝓕'.T.F (D.e c)).surf .exponential o).Z := by
      rintro _ rfl; exact ((𝓕'.T.F (D.e c)).isoZero .exponential).mapsTo_Z
    exact key _ _
  have hZ' : MapsTo (D.χ c).φ.symm ((𝓕'.T.F (D.e c)).surf .exponential o').Z ((D.χ c).φ ⁻¹' ((𝓕'.T.F (D.e c)).surf .exponential o').Z) := fun y hy => by
    change (D.χ c).φ ((D.χ c).φ.symm y) ∈ ((𝓕'.T.F (D.e c)).surf .exponential o').Z; rwa [(D.χ c).φ.apply_symm_apply]
  have h2 := mk_surfZero (𝓕'.T.isUniformizing (D.e c)) (A := (𝓕'.pieceVar (D.e c)).A) (𝓕'.pieceVar_val (D.e c)) (hc (D.e c)) hZ (fderiv ℝ (parFun D c) 0 (w c))
  have h3 := par_mk_variation (D := D) c (hy c) rfl hZ' (w c)
  refine Eq.trans (congrArg (H1.mk (Y' (D.e c)).j (markedPieces B' P' (D.e c)).Z) ?_) ((congrArg (H1.map _ hZ) h3).symm.trans h2.symm)
  let e2 := HolEmb.ofDiffeo (g := (D.χ c).φ.symm) (IsHolDiffeo.symm (D.χ c).holo)
  let e3 := HolEmb.ofDiffeo (g := (surfZero (F := 𝓕'.T.F (D.e c)) (hc (D.e c))).φ.symm) (IsHolDiffeo.symm (surfZero (F := 𝓕'.T.F (D.e c)) (hc (D.e c))).holo)
  rw [gluedVar]
  refine (DomainVar.pullΩ_pullSigma (domIso D hc).symm (fun c => neckVarN (𝓕.parO p₀ c) (𝓕.T.isUniformizing c)) (HolEmb.mkSigma Y' (D.e c)) c (e2.comp e3) (fun y => domIso_symm_apply D hc c y) w).trans ?_
  exact (HolEmb.pullΩ_comp e2 e3 _).trans (congrArg (fun B => e3.pullΩ (e2.pullΩ B)) (neckVarN_A (𝓕.parO p₀ c) (𝓕.T.isUniformizing c) (w c)))

end BuildingFamily

end SFT
