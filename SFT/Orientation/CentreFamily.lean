import SFT.Building.IndexOrbitVar
import SFT.Building.RestrictPieces
import SFT.Perturbation.CylinderGermFamily

/-!
# The variations of the domain which a building family gives

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

A family of deformations of a building consists of one good deformation for every piece. Its derivative at the centre is a space of variations of `(j, Z)` for the whole surface, with `Z` the marked points, punctures, nodal points and additional points.

* `DomainVar.castJ`: variations for an equal complex structure;
* **`DomainVar.sigma`**: the variations of the pieces give the variations of the union;
* **`BuildingFamily.domainVar`**: the variations of a building family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

namespace DomainVar

section Cast

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k k' : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The same variations for an equal complex structure. -/
def castJ (e : k = k') (𝒱 : DomainVar k Z V) : DomainVar k' Z V := e ▸ 𝒱

theorem castJ_val (e : k = k') (𝒱 : DomainVar k Z V) (v : V) : ((𝒱.castJ e).A v).val = (𝒱.A v).val := by
  subst e; rfl

end Cast

section Sigma

variable {I : Type} [Finite I] {Y : I → NodalSurface 0}

theorem isClosed_range_mkSigma (c : I) : IsClosed (range (HolEmb.mkSigma Y c).f) :=
  (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).isClosed_range

/-- The piece in which a component lies. -/
def pieceIdx (C : ConnectedComponents (NodedSurface.sigma Y).S) : I := (Quotient.out C : (NodedSurface.sigma Y).S).1

theorem pieceIdx_mk (x : (NodedSurface.sigma Y).S) : pieceIdx (ConnectedComponents.mk x) = x.1 := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hc : Continuous fun q : (NodedSurface.sigma Y).S => (q.1 : I) := continuous_sigma fun c => continuous_const
  have h1 : ConnectedComponents.mk (Quotient.out (ConnectedComponents.mk x) : (NodedSurface.sigma Y).S) = ConnectedComponents.mk x := Quotient.out_eq _
  exact isPreconnected_connectedComponent.constant hc.continuousOn (ConnectedComponents.coe_eq_coe'.1 h1) mem_connectedComponent

/-- A form on the union is given by its restrictions to the pieces. -/
theorem omega_ext_sigma {A B : Omega01 (NodedSurface.sigma Y).j} (h : ∀ c, (HolEmb.mkSigma Y c).pullΩ A = (HolEmb.mkSigma Y c).pullΩ B) : A = B := Omega01.ext fun x v => by
  have h1 := (HolEmb.mkSigma Y x.1).val_eq_of_pull (h x.1) x.2
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h1

/-- The form on the union with given restrictions. -/
def sumΩ (A : ∀ c, Omega01 (Y c).j) : Omega01 (NodedSurface.sigma Y).j :=
  patchΩ fun C => (HolEmb.mkSigma Y (pieceIdx C)).extΩ (isClosed_range_mkSigma _) (A (pieceIdx C))

theorem pull_sumΩ (A : ∀ c, Omega01 (Y c).j) (c : I) : (HolEmb.mkSigma Y c).pullΩ (sumΩ A) = A c := by
  refine Eq.trans (Omega01.ext fun y v => ?_) ((HolEmb.mkSigma Y c).pull_extΩ (isClosed_range_mkSigma c) (A c))
  refine (HolEmb.mkSigma Y c).tf_inj y ?_
  rw [HolEmb.tf_pullΩ, HolEmb.tf_pullΩ]
  change ((HolEmb.mkSigma Y (pieceIdx (ConnectedComponents.mk ((HolEmb.mkSigma Y c).f y)))).extΩ (isClosed_range_mkSigma _) (A (pieceIdx (ConnectedComponents.mk ((HolEmb.mkSigma Y c).f y))))).val _ _ = _
  have e : pieceIdx (ConnectedComponents.mk ((HolEmb.mkSigma Y c).f y)) = c := pieceIdx_mk _
  have key : ∀ d, d = c → ((HolEmb.mkSigma Y d).extΩ (isClosed_range_mkSigma _) (A d)).val ((HolEmb.mkSigma Y c).f y) = ((HolEmb.mkSigma Y c).extΩ (isClosed_range_mkSigma _) (A c)).val ((HolEmb.mkSigma Y c).f y) := fun d hd => by subst hd; rfl
  rw [key _ e]

theorem sumΩ_val (A : ∀ c, Omega01 (Y c).j) (x : (NodedSurface.sigma Y).S) : (sumΩ A).val x = (A x.1).val x.2 := by
  have h1 : tf (HolEmb.mkSigma Y x.1).f x.2 = ContinuousLinearMap.id ℝ E2 := mfderiv_sigmaMk (M := fun c => (Y c).S) x.1 x.2
  ext1 v
  have h2 := (HolEmb.mkSigma Y x.1).tf_pullΩ (sumΩ A) x.2 v
  rw [pull_sumΩ, h1] at h2
  exact h2.symm

variable {Z : ∀ c, Set (Y c).S} {V : I → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module ℝ (V c)]

/-- **The variations of the pieces give the variations of the union.** -/
def sigma (𝒱 : ∀ c, DomainVar (Y c).j (Z c) (V c)) : DomainVar (NodedSurface.sigma Y).j {x | x.2 ∈ Z x.1} (∀ c, V c) where
  A :=
    { toFun := fun v => sumΩ fun c => (𝒱 c).A (v c)
      map_add' := fun v w => omega_ext_sigma fun c => by
        rw [map_add, pull_sumΩ, pull_sumΩ, pull_sumΩ]; exact map_add _ _ _
      map_smul' := fun r v => omega_ext_sigma fun c => by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) r (sumΩ _), map_smul, pull_sumΩ, pull_sumΩ, ← RCLike.real_smul_eq_coe_smul (K := ℂ) r]
        exact map_smul _ _ _ }
  off v x hx := by
    have h1 : ∀ᶠ y in 𝓝 x.2, ((𝒱 x.1).A (v x.1)).val y = 0 := (𝒱 x.1).off _ _ hx
    have h2 : map (HolEmb.mkSigma Y x.1).f (𝓝 x.2) = 𝓝 x := (HolEmb.mkSigma Y x.1).emb.map_nhds_eq x.2
    have h3 : ∀ᶠ y in map (HolEmb.mkSigma Y x.1).f (𝓝 x.2), (sumΩ fun c => (𝒱 c).A (v c)).val y = 0 :=
      eventually_map.2 (h1.mono fun y hy => (sumΩ_val _ _).trans hy)
    exact h2 ▸ h3
  bij := by
    have hm : ∀ c, MapsTo (HolEmb.mkSigma Y c).f (Z c) {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1} := fun c x hx => hx
    constructor
    · intro v w e
      funext c
      refine (𝒱 c).bij.1 ?_
      have h1 : H1.mk (Y c).j (Z c) ((HolEmb.mkSigma Y c).pullΩ (sumΩ fun c => (𝒱 c).A (v c))) = H1.mk (Y c).j (Z c) ((HolEmb.mkSigma Y c).pullΩ (sumΩ fun c => (𝒱 c).A (w c))) :=
        have : Nonempty (NodedSurface.sigma Y).S := ⟨⟨c, (Y c).nonempty.some⟩⟩
        congrArg (HolEmb.pullH (X := (NodedSurface.sigma Y).conn) (HolEmb.mkSigma Y c) (hm c)) (show H1.mk (NodedSurface.sigma Y).j {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1} (sumΩ fun c => (𝒱 c).A (v c)) = H1.mk _ _ (sumΩ fun c => (𝒱 c).A (w c)) from e)
      have h2 : ∀ v : ∀ c, V c, (HolEmb.mkSigma Y c).pullΩ (sumΩ fun c => (𝒱 c).A (v c)) = (𝒱 c).A (v c) := fun v => pull_sumΩ _ c
      exact (congrArg (H1.mk (Y c).j (Z c)) (h2 v)).symm.trans (h1.trans (congrArg (H1.mk (Y c).j (Z c)) (h2 w)))
    · intro y
      obtain ⟨B, rfl⟩ := Submodule.mkQ_surjective _ y
      choose v hv using fun c => (𝒱 c).bij.2 (H1.mk (Y c).j (Z c) ((HolEmb.mkSigma Y c).pullΩ B))
      refine ⟨v, ?_⟩
      have h1 : ∀ c, ∃ ξ ∈ Gamma0 (Z c), IsDbar (Y c).j ξ ((𝒱 c).A (v c) - (HolEmb.mkSigma Y c).pullΩ B).val := fun c =>
        H1.mk_eq_zero.1 ((map_sub (imDbar _ _).mkQ _ _).trans (sub_eq_zero.2 (hv c)))
      choose ξ hξ hd using h1
      choose η hη hη1 hη2 using fun c => (HolEmb.mkSigma Y c).exists_extV (Z := {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1}) (isClosed_range_mkSigma c) (hξ c)
      have h3 : (sumΩ fun c => (𝒱 c).A (v c)) - B = sumΩ fun c => (𝒱 c).A (v c) - (HolEmb.mkSigma Y c).pullΩ B :=
        omega_ext_sigma fun c => by rw [map_sub, pull_sumΩ, pull_sumΩ]
      have h4 : H1.mk (NodedSurface.sigma Y).j {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1} ((sumΩ fun c => (𝒱 c).A (v c)) - B) = 0 :=
        H1.mk_eq_zero.2 ⟨patchV fun C => η (pieceIdx C), patchV_mem fun C => hη _, h3 ▸ isDbar_patch fun C =>
          have : Nonempty (NodedSurface.sigma Y).S := ⟨Quotient.out C⟩
          (HolEmb.mkSigma Y (pieceIdx C)).isDbar_ext (X := (NodedSurface.sigma Y).conn) (isClosed_range_mkSigma _) (hη _).1 (hη1 _) (hη2 _) (hd _)⟩
      exact sub_eq_zero.1 ((map_sub (imDbar _ _).mkQ _ _).symm.trans h4)

end Sigma

end DomainVar

/-! ## The variations of a building family -/

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F₀ : Set (NodedSurface.sigma Y).S}

/-- The variations of one piece. -/
def BuildingFamily.pieceVar (𝓕 : BuildingFamily B P F₀) (c : I) : DomainVar (Y c).j (markedPieces B P c).Z (𝓕.S.G c).𝔡.E :=
  DomainVar.castJ (M := (markedPieces B P c).X.S) (𝓕.S.G c).𝔡.j_zero (DomainVar.ofGood (𝓕.S.G c).𝔡)

theorem BuildingFamily.pieceVar_val (𝓕 : BuildingFamily B P F₀) (c : I) (v : (𝓕.S.G c).𝔡.E) (x : (Y c).S) :
    ((𝓕.pieceVar c).A v).val x = fderiv ℝ (fun w => ((𝓕.S.G c).𝔡.j w).J x) 0 v :=
  congrFun (DomainVar.castJ_val (M := (markedPieces B P c).X.S) (𝓕.S.G c).𝔡.j_zero (DomainVar.ofGood (𝓕.S.G c).𝔡) v) x

/-- **The variations of the domain** given by a building family: `v ↦ ∂_v j(0)`. -/
def BuildingFamily.domainVar (𝓕 : BuildingFamily B P F₀) : DomainVar (NodedSurface.sigma Y).j {x | x.2 ∈ (markedPieces B P x.1).Z} 𝓕.DefPar :=
  DomainVar.sigma 𝓕.pieceVar

theorem BuildingFamily.domainVar_val (𝓕 : BuildingFamily B P F₀) (v : 𝓕.DefPar) (x : (NodedSurface.sigma Y).S) :
    (𝓕.domainVar.A v).val x = fderiv ℝ (fun w => ((𝓕.S.G x.1).𝔡.j w).J x.2) 0 (v x.1) :=
  (DomainVar.sumΩ_val (fun c => (𝓕.pieceVar c).A (v c)) x).trans (𝓕.pieceVar_val _ _ _)

/-- The points at which the variations vanish are the special points and the additional points. -/
theorem mem_marked_iff {x : (NodedSurface.sigma Y).S} : x.2 ∈ (markedPieces B P x.1).Z ↔ x ∈ B.special ∪ P := by
  have h1 : x.2 ∈ nodalPts (markedPieces B P x.1).X ↔ x ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.symm
  have h2 : x.2 ∈ (markedPieces B P x.1).marks ↔ x ∈ B.neg ∪ B.mark ∪ B.pos ∪ P := mem_marks_markedPieces
  refine (or_congr h2 h1).trans ⟨?_, ?_⟩
  · rintro ((h | h) | h)
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  · rintro ((h | h) | h)
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]

end SFT
