import GWMemoir.Torus4GlobT3

/-!
# The chart map of `12 | 34` into the smooth chart: the local form suffices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Theorem 3.13,
Lemma 3.17, pp. 70–74), with Theorem 2.55 and its corollary, for the family of
`GWMemoir.Torus4Glob`.

`T4gNodeSmSc` asks for one inverse `g` of `τ(p) = (λ(a), [ξ_p])` on the whole region `a ≠ 0` of
`O_q`.  The memoir's argument is local in `p`: near each point it compares the two charts through
the gluing and a reparametrization.  Here the local statement is shown to suffice.

* **`t4g_isScDiffeoOn_of_local`**: a map which is injective on `U` and an sc-diffeomorphism near
  each point of `U` (onto the image of a neighbourhood) is an sc-diffeomorphism of `U` onto
  `f(U)` (`IsScSmoothOn.of_locally`, the inverse `Function.invFunOn`).
* `t4gOQ_nonempty`: `(0, 0)` lies in `O_q` (`π₀ 0 = 0`).
* `t4gTau_injOn`: `τ` is injective on `a ≠ 0` (the objects of the nodal chart determine the point).
* `T4gNodeSmScLoc`: the local form of `T4gNodeSmSc`; **`t4g_nodeSmSc_of_loc`**: it implies
  `T4gNodeSmSc`; `t4g_nodeChartE_zero_of_loc`: the chart map of `12 | 34` with its end.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Sc-diffeomorphisms from local ones -/

section Local

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X} {P' : MPolyfold Y}

/-- **An injective local sc-diffeomorphism is an sc-diffeomorphism onto its image**: if `f` is
injective on `U` and every point of `U` has a neighbourhood `W ⊆ U` such that `f : W → f(W)` is an
sc-diffeomorphism, then `f : U → f(U)` is one, with the inverse `Function.invFunOn f U`. -/
theorem t4g_isScDiffeoOn_of_local [Nonempty X] {f : X → Y} {U : Set X} (hinj : InjOn f U)
    (hloc : ∀ x ∈ U, ∃ (W : Set X) (g : Y → X), x ∈ W ∧ W ⊆ U ∧
      P.IsScDiffeoOn P' f g W (f '' W)) :
    ∃ g : Y → X, P.IsScDiffeoOn P' f g U (f '' U) := by
  classical
  set g := Function.invFunOn f U with hg
  have hl : LeftInvOn g f U := hinj.leftInvOn_invFunOn
  have hU : IsOpen U := isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨W, _g, hxW, hWU, hd⟩ := hloc x hx
    exact ⟨W, hWU, hd.isOpen_source, hxW⟩
  have hV : IsOpen (f '' U) := isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨W, _g, hxW, hWU, hd⟩ := hloc x hx
    exact ⟨f '' W, image_mono hWU, hd.isOpen_target, x, hxW, rfl⟩
  refine ⟨g, ?_, ?_, mapsTo_image f U, ?_, fun x hx => hl hx, ?_⟩
  · refine MPolyfold.IsScSmoothOn.of_locally hU fun x hx => ?_
    obtain ⟨W, _g, hxW, hWU, hd⟩ := hloc x hx
    exact ⟨W, hd.isOpen_source, hxW, hWU, hd.isScSmoothOn⟩
  · refine MPolyfold.IsScSmoothOn.of_locally hV fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨W, g', hxW, hWU, hd⟩ := hloc x hx
    refine ⟨f '' W, hd.isOpen_target, ⟨x, hxW, rfl⟩, image_mono hWU, ?_⟩
    refine hd.isScSmoothOn_inv.congr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hd.left_inv w hw, hl (hWU hw)]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl hx]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl hx]

end Local

/-! ## 2. The local form of `T4gNodeSmSc` -/

section Chart

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L) (j : Fin N)

local notation "OQ" => t4gOQ L hsq (c j)
local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos
set_option quotPrecheck false in
local notation "PQ" => saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG Neck.isCutoff_stdCutoff
local notation "τ" => t4gTau L hsq As δs h0s hmonos c j

/-- `(0, 0)` lies in `O_q`: `0` is in the parameter ball, `π₀ 0 = 0`, and `‖0‖ < r_q/(K+1)`. -/
instance t4gOQ_nonempty : Nonempty (ULift.{1} OQ) := by
  refine ⟨ULift.up ⟨(0, 0), ⟨?_, map_zero _⟩, ?_⟩⟩
  · change ‖(0 : ℂ)‖ < saA1 (c j).hG
    rw [norm_zero]
    exact saA1_pos (c j).hG
  · change ‖(0 : (secScN (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG) 0)‖ < saQRad (E := E) (c j).q
    rw [norm_zero]
    exact saQRad_pos (c j).q

/-- **The local form of `T4gNodeSmSc`**: lifts `ξ_p` of `u_p` over `a ≠ 0`, and near every point
of `{a ≠ 0} ⊂ O_q` a neighbourhood on which `p ↦ (λ(a), [ξ_p])` is an sc-diffeomorphism onto its
image. -/
def T4gNodeSmScLoc : Prop :=
  ∃ ξ : OQ → (secSc As δs h0s hmonos) 0,
    (∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p)) ∧
    ∀ p₀ ∈ t4gV L hsq c j, ∃ (W : Set (ULift.{1} OQ)) (g : TO → ULift.{1} OQ),
      p₀ ∈ W ∧ W ⊆ t4gV L hsq c j ∧
      (PQ).IsScDiffeoOn (torus4Poly torus4ΛStd L As δs h0s hmonos) (τ ξ) g W (τ ξ '' W)

variable {L hsq As δs h0s hmonos c j}

include hskew in
/-- **`τ` is injective on `a ≠ 0`**: equal images give equal objects of the nodal chart
(`t4g_obj_tau`), and its objects determine the point. -/
theorem t4gTau_injOn {ξ : OQ → (secSc As δs h0s hmonos) 0}
    (hξ : ∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p)) :
    InjOn (τ ξ) (t4gV L hsq c j) := by
  intro p hp p' hp' h
  have e := (t4g_obj_tau (hskew := hskew) hξ p hp).symm.trans
    ((congrArg (fun z => ((t4gZPsi L hsq hskew As δs h0s hmonos c none).obj z).1) h).trans
      (t4g_obj_tau (hskew := hskew) hξ p' hp'))
  exact (t4gZPsi L hsq hskew As δs h0s hmonos c (some (0, j))).injective_obj (Subtype.ext e)

include hskew in
/-- **The local form implies `T4gNodeSmSc`.** -/
theorem t4g_nodeSmSc_of_loc (H : T4gNodeSmScLoc L hsq As δs h0s hmonos c j) :
    T4gNodeSmSc L hsq As δs h0s hmonos c j := by
  obtain ⟨ξ, hξ, hloc⟩ := H
  obtain ⟨g, hg⟩ := t4g_isScDiffeoOn_of_local (t4gTau_injOn hskew hξ) hloc
  exact ⟨ξ, g, hξ, hg⟩

/-- The chart map of `12 | 34` with its end `0`, from the local form. -/
theorem t4g_nodeChartE_zero_of_loc (H : T4gNodeSmScLoc L hsq As δs h0s hmonos c j) :
    T4gNodeChartE L hsq hskew As δs h0s hmonos c 0 j :=
  t4g_nodeChartE_zero (t4g_nodeSmSc_of_loc hskew H)

end Chart

end GWMemoir
