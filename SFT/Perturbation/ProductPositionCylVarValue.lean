import SFT.Perturbation.ProductPositionCylVarCurve
import SFT.Building.FilledCoreValue

/-!
# The derivative of the values of `∂̄_J̃` along the variations on a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3; Wendl, *Lectures on Symplectic Field Theory* (arXiv 1612.01009), Lecture 7.

Let `U` be a trivial cylinder of the building at the centre of the chart `X`, `w` a smooth field, and `q_t = cutP (f (famP (t w)))` the points of the chart with the reparametrized map of `v₀ + t w` on `U`.

* `glW_cutP`: the glued map of `cutP q` on `U` and off `U`.
* **`Change.hasDerivAt_value`**: if the centre solves the equation on `U`, the derivative of `T w_t + K(w_t) T w_t j_t` at `t = 0` is the linearized operator, applied to the derivative `ξ` of the maps `(id × R)(v₀ + t w)`. The change of the domain and of the levels do not occur.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The glued map -/

/-- A function of `t` and of a point, along a curve. -/
theorem contDiffAt_along {Y : NodedSurface} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × Y.S → V} {g : ℝ → Y.S} {x : Y.S} (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ F (0, x)) (hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ g 0) (h0 : g 0 = x) :
    ContDiffAt ℝ ∞ (fun t => F (t, g t)) 0 := by
  subst h0
  exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (0 : ℝ) hF (contMDiffAt_id.prodMk hg)).contDiffAt

/-- A function of a parameter and of a point, for a curve of parameters. -/
theorem contMDiffAt_param {Y Z : NodedSurface} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P × Y.S → Z.S} {b : ℝ → P} {x : Y.S} (hF : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (b 0, x)) (hb : ContDiffAt ℝ ∞ b 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : ℝ × Y.S => F (b p.1, p.2)) (0, x) :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (0, x) hF ((ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (0, x) hb.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd)

theorem contMDiffAt_slice {Y Z : NodedSurface} {F : ℝ × Y.S → Z.S} {x : Y.S} (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (0, x)) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ (fun t => F (t, x)) 0 :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (0 : ℝ) hF (contMDiffAt_id.prodMk contMDiffAt_const)

namespace ChartData

variable {X : ChartData δ} {x₀ : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡)

open SFT.Filler

/-- The glued map of `cutP q` is its map. -/
theorem glW_cutP (q : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : glW X (cutP ht hnat q) y = (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (cutP ht hnat q).1.2.2 y) :=
  congrArg (cvT X.N).symm (glueAt_cutP ht hnat q (X.𝓕.agrees_parO (cutP ht hnat q)) hy)

theorem glW_center {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : glW X X.center y = (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y) :=
  congrArg (cvT X.N).symm (glueAt_eq_mapOf (mem_glueDom X.center_mem) (fun _ => rfl) (X.𝓕.agrees_parO X.center) (fun j h0 => absurd ((pairGl_eq _ j).trans (BuildingFamily.glPar_zero _ _)) h0) hy)

end ChartData

/-! ## 2. The derivative -/

namespace Perturbation.Change

attribute [local instance] marksFintype

open SFT.Filler ChartData

variable {X : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem)} (C : Change X X X.center_mem Φ₀) {x₀ : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡)

/-- The points of the chart over `t w`. -/
def crv (w : (ZSp δ X.hB X.N) 0) (t : ℝ) : X.Sp 0 := X.cutP ht hnat (C.f (X.famP (t • w)))

theorem tendsto_smul_zero (w : (ZSp δ X.hB X.N) 0) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
  simpa using h.tendsto 0

/-- **The derivative of the values of the Cauchy–Riemann operator along `crv w`.** -/
theorem hasDerivAt_value (hΦ : ∀ z, Φ₀.φ.φ z = z) (𝒜 : Ambient J (emC X.L)) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {w : (ZSp δ X.hB X.N) 0} (hw : w ∈ (ZSp δ X.hB X.N).smooth) {y : (NodedSurface.sigma X.Y).S} (hyU : y ∈ connectedComponent x₀)
    (hy : y ∉ X.B.punct) (h0 : ∀ᶠ x in 𝓝 y, ∀ v, X.Srf.d (glW X X.center) x v + 𝒜.aK (glW X X.center x).2 (X.Srf.d (glW X X.center) x (X.Srf.j.J x v)) = 0)
    {ξ : X.Srf.S → ℝ × (Fin X.N → ℝ)} (hξ : ∀ᶠ x in 𝓝 y, HasDerivAt (fun t : ℝ => (cvT X.N).symm (uOf (X.famP (t • w)) x)) (ξ x) 0) (hξd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ξ y) (v : E2) :
    HasDerivAt (fun t : ℝ => X.Srf.d (glW X (C.crv ht hnat w t)) y v + 𝒜.aK (glW X (C.crv ht hnat w t) y).2 (X.Srf.d (glW X (C.crv ht hnat w t)) y (jP X (C.crv ht hnat w t) y v)))
      (X.Srf.d ξ y v + (fderiv ℝ 𝒜.aK (glW X X.center y).2 (ξ y).2 (X.Srf.d (glW X X.center) y (X.Srf.j.J y v)) + 𝒜.aK (glW X X.center y).2 (X.Srf.d ξ y (X.Srf.j.J y v)))) 0 := by
  -- a compact neighbourhood of `y`
  have hyn : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun h => h.elim hy fun h => hy ((isCut_cyl ht).node y hyU h)
  have hG : IsOpen ((X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ connectedComponent x₀) := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl.inter isOpen_connectedComponent
  obtain ⟨C', c1, c2, c3⟩ := exists_compact_between (isCompact_singleton (x := y)) hG (singleton_subset_iff.2 ⟨hyn, hyU⟩)
  have hC'n : C' ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 (c2 rfl)
  have hC' : Core X C' := ⟨c1, fun x hx => (c3 hx).1⟩
  have hCA := hC'.union (core_anchorSet X)
  have hdom : ∀ x ∈ C' ∪ anchorSet X, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar X.center.1) := fun x _ => mem_dom_of_offGlued (mem_glueDom X.center_mem) fun j h0 => absurd ((pairGl_eq _ j).trans (BuildingFamily.glPar_zero _ _)) h0
  obtain ⟨θ, V, K₀, hV, hb, hK₀, hfl, hθ⟩ := C.exists_coreLift hCA hdom
  let b : ℝ → C.Par := fun t => C.parAt (X.famP (t • w))
  have hbs : ContDiffAt ℝ ∞ b 0 := C.contDiffAt_parAt h hw
  have hb0 : b 0 = C.b₀ := C.parAt_zero w
  let u : ℝ → CoreMap X := fun t => uOf (X.famP (t • w))
  let c : ℝ → ℝ := fun t => X.lam (flo X.hB y) - C.avg θ (b t) (u t) (flo X.hB y)
  let ψ : ℝ × X.Srf.S → X.Srf.S := fun p => θ (b p.1) p.2
  have hψs : ∀ x ∈ C' ∪ anchorSet X, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ψ (0, x) := fun x hx => by
    have h1 := (hθ _ hb x hx).1
    rw [← hb0] at h1
    exact contMDiffAt_param (F := fun z : C.Par × X.Srf.S => θ z.1 z.2) h1 hbs
  have hψ0 : ∀ x ∈ C' ∪ anchorSet X, ψ (0, x) = x := fun x hx => by
    change θ (b 0) x = x
    rw [hb0]; exact C.lift_refl hΦ (hdom x hx) (hθ _ hb x hx).2.1
  have hus : ∀ x, x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts → ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN X.N) ∞ (fun p : ℝ × X.Srf.S => u p.1 p.2) (0, x) := fun x hx => contMDiffAt_uOf_famP h hw hx 0
  have hcs : ContDiffAt ℝ ∞ c 0 := by
    refine contDiffAt_const.sub (contDiffAt_const.mul (ContDiffAt.sum fun υ hυ => ?_))
    have h1 : υ ∈ C' ∪ anchorSet X := Or.inr (mem_iUnion.2 ⟨_, hυ⟩)
    exact contDiffAt_fst.comp (0 : ℝ) (contDiffAt_along (hus υ (hCA.2 υ h1)) (contMDiffAt_slice (hψs υ h1)) (hψ0 υ h1))
  -- the family of maps
  let W : ℝ × X.Srf.S → ℝ × (Fin X.N → ℝ) := fun p => (cvT X.N).symm (u p.1 p.2) + (c p.1, 0)
  have hW : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ W (0, y) := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun p : ℝ × X.Srf.S => (cvT X.N).symm (u p.1 p.2)) (0, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN X.N)) (0, y) (cvT X.N).symm.contDiff.contMDiff.contMDiffAt (hus y hyn)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun p : ℝ × X.Srf.S => ((c p.1, 0) : ℝ × (Fin X.N → ℝ))) (0, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (0, y) (hcs.prodMk contDiffAt_const).contMDiffAt contMDiffAt_fst
    exact h1.add h2
  have hcd : HasDerivAt c (deriv c 0) 0 := (hcs.differentiableAt (by simp)).hasDerivAt
  have hξ' : ∀ᶠ x in 𝓝 y, HasDerivAt (fun t => W (t, x)) (ξ x + (deriv c 0, 0)) 0 := by
    filter_upwards [hξ] with x hx using hx.add (hcd.prodMk (hasDerivAt_const _ _))
  have hW0 : ∀ᶠ x in 𝓝 y, W (0, x) = ((glW X X.center x).1 + c 0, (glW X X.center x).2) := by
    filter_upwards [hC'n] with x hx
    have h1 : u 0 x = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x := by
      change mapOf δ X.𝓕.𝔅 X.L X.hB (X.famP ((0 : ℝ) • w)).1.2.2 x = _
      rw [zero_smul, famP_zero]; rfl
    change (cvT X.N).symm (u 0 x) + (c 0, 0) = _
    rw [h1, ← glW_center fun h' => hC'.2 x hx (Or.inl h')]
    exact Prod.ext rfl (add_zero _)
  have hdW0 : ∀ᶠ x in 𝓝 y, X.Srf.d (fun x => W (0, x)) x = X.Srf.d (glW X X.center) x := by
    filter_upwards [hW0.eventually_nhds] with x hx using d_shift _ hx
  have hdξ : X.Srf.d (fun x => ξ x + (deriv c 0, 0)) y = X.Srf.d ξ y := d_shift (deriv c 0) (Eventually.of_forall fun x => Prod.ext rfl (add_zero _))
  -- the function `K`
  let K : ℝ × (Fin X.N → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ) := fun z => 𝒜.aK z.2
  have hK : ContDiff ℝ ∞ K := 𝒜.contDiff_aK.comp contDiff_snd
  have hKd : ∀ z ζ, fderiv ℝ K z ζ = fderiv ℝ 𝒜.aK z.2 ζ.2 := fun z ζ => by
    have h1 := ((𝒜.contDiff_aK.differentiable (by simp)) z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    exact congrArg (fun T : (ℝ × (Fin X.N → ℝ)) →L[ℝ] _ => T ζ) h1.fderiv
  -- the points near the centre
  have ht0 : Tendsto (fun t : ℝ => X.famP (t • w)) (𝓝 0) (𝓝 X.center) := (tendsto_famP h).comp (tendsto_smul_zero w)
  have hleft : ∀ᶠ t : ℝ in 𝓝 0, Left X (X.famP (t • w)) := (tendsto_smul_zero w).eventually eventually_famP
  have hrng : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∉ X.B.punct, (u t x).2 ∈ range X.L.emb := (tendsto_smul_zero w).eventually eventually_famP_range
  have hO : ∀ᶠ t : ℝ in 𝓝 0, C.crv ht hnat w t ∈ X.O := ((tendsto_smul_zero w).eventually (C.eventually_famV ht hnat h)).mono fun t ht => ht.2.2
  have hiso := ht0.eventually C.eventually_iso_left
  have hUo := ht0.eventually (C.eventually_uOf_left hC' (visible_center hC') hV hb hK₀ hfl fun b hb x hx => (hθ b hb x hx).2)
  have hho := ht0.eventually (C.eventually_holo_left (visible_center hC') hV hb fun b hb x hx => ⟨(hθ b hb x (Or.inl hx)).1, (hθ b hb x (Or.inl hx)).2.1⟩)
  have hcut : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : X.Srf.S, x ∈ connectedComponent x₀ → (X.strJ (C.crv ht hnat w t).2).J x = (X.strJ (C.f (X.famP (t • w))).2).J x := by
    have h1 := eventually_cutDef_J (q := fun c => (hnat c).choose) (fun c => (hnat c).choose_spec) x₀
    have h2 := (continuous_snd.tendsto X.center).eventually h1
    have h3 := ht0.eventually (eventually_nhdsWithin_iff.1 (C.tendsto_f_left.eventually h2))
    filter_upwards [h3, hleft] with t a1 a2 x hx using (a1 a2.1 x).1 hx
  have hjP : ∀ᶠ t : ℝ in 𝓝 0, jP X (C.crv ht hnat w t) y = (MultiDisks.withK (X.str (C.f (X.famP (t • w))))).j.J y := by
    filter_upwards [hO, hiso, hleft, hcut] with t a1 a2 a3 a4
    obtain ⟨-, -, -, hq, -⟩ := a2 a3
    rw [jP, withK_str a1, withK_str hq]; exact a4 y hyU
  have hj : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => ψ (t, x)) y) (jP X (C.crv ht hnat w t) y v) = X.Srf.j.J (ψ (t, y)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => ψ (t, x)) y) v) := by
    filter_upwards [hho, hleft, hjP] with t a1 a2 a3 v
    rw [a3]
    refine (a1 a2 y hC'n v).trans ?_
    have h1 : (MultiDisks.withK (X.str (X.famP (t • w)))).j.J (ψ (t, y)) = X.Srf.j.J (ψ (t, y)) := by
      rw [str_famP, withK_str X.center_mem]; exact strJ_zero _
    exact congrArg (fun T : E2 →L[ℝ] E2 => T _) h1
  let _ := X.hB.fintypeFree
  have hflo := flo_near X.hB y
  -- the glued maps
  have hgl : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ x in 𝓝 y, glW X (C.crv ht hnat w t) x = W (t, ψ (t, x)) := by
    filter_upwards [hUo, hleft, hrng, hbs.continuousAt.eventually (hb0 ▸ hV.mem_nhds hb)] with t a1 a2 a3 a4
    filter_upwards [hC'n, hflo] with x hx hf
    have hx' : x ∉ X.B.punct := fun h' => hC'.2 x hx (Or.inl h')
    have h1 : glW X (C.crv ht hnat w t) x = (cvT X.N).symm (uOf (C.f (X.famP (t • w))) x) := by
      rw [crv, glW_cutP ht hnat _ hx', (uOf_cutP ht hnat _ x).1 (c3 hx).2]; rfl
    obtain ⟨q, hq⟩ := a3 (ψ (t, x)) fun h' => hK₀.2 _ (hθ _ a4 x (Or.inl hx)).2.2.1 (Or.inl h')
    rw [h1, a1 a2 x hx]
    have h2 : C.Θ (u t (ψ (t, x))).2 = (u t (ψ (t, x))).2 := by rw [← hq]; exact C.Θ_emb q
    have h3 : C.newU θ (C.parAt (X.famP (t • w))) (uOf (X.famP (t • w))) x = ((u t (ψ (t, x))).1 + c t, (u t (ψ (t, x))).2) := by
      refine Prod.ext ?_ h2
      change (u t (ψ (t, x))).1 - C.avg θ (b t) (u t) (flo X.hB x) + X.lam (flo X.hB x) = _
      rw [hf]; ring
    rw [h3]
    exact Prod.ext rfl (add_zero _).symm
  have key := hasDerivAt_cr_surface (Y := X.Srf) (W := W) (y₀ := y) hW hK hξ' ?_ ?_ (hψs y (Or.inl (mem_of_mem_nhds hC'n))) ?_ hj v
  · have h1 : X.Srf.d (fun x => W (0, x)) y = X.Srf.d (glW X X.center) y := hdW0.self_of_nhds
    have h2 : (W (0, y)).2 = (glW X X.center y).2 := (congrArg Prod.snd hW0.self_of_nhds : (W (0, y)).2 = ((glW X X.center y).1 + c 0, (glW X X.center y).2).2)
    rw [hdξ, h1, hKd, h2] at key
    have h3 : (ξ y + ((deriv c 0, 0) : ℝ × (Fin X.N → ℝ))).2 = (ξ y).2 := add_zero _
    rw [h3] at key
    change HasDerivAt _ (X.Srf.d ξ y v + (_ + 𝒜.aK (W (0, y)).2 _)) 0 at key
    rw [h2] at key
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [hgl] with t a1
    have h4 : X.Srf.d (glW X (C.crv ht hnat w t)) y = X.Srf.d (fun x => W (t, ψ (t, x))) y := Filter.EventuallyEq.mfderiv_eq a1
    beta_reduce
    rw [h4, a1.self_of_nhds]
  · exact hξd.add mdifferentiableAt_const
  · filter_upwards [hdW0, hW0, h0] with x a1 a2 a3 v
    rw [a1]
    change _ + 𝒜.aK (W (0, x)).2 _ = 0
    rw [a2]; exact a3 v
  · filter_upwards [hC'n] with x hx using hψ0 x (Or.inl hx)

end Perturbation.Change

end SFT
