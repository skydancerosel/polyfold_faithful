import GWMemoir.G2D4

/-!
# The cocycle `h ↦ T_h` of the pull-back of forms, and its local condition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 6–8) and §3.6
(pp. 91–98, Proposition 3.39), for a family of uniformizers `Ψ_i` of the category of stable maps
with one marked point, with bundle data `C_i` read as forms (`G2dCh`).

* **`g2dCoc`**: if there are operators over all transitions (`G2dIso`), the maps
  `T_h : L_i(s h) → L_j(t h)` with **`h^* σ(T_h v) = σ(v)`** (`g2dCoc_rel`) form a cocycle
  `G2cCocycle`: `T_h` is the pull-back of forms by `h⁻¹`.  They are determined by this equation
  (`g2dCoc_eq`), hence multiplicative, and for `h = Ψ(g, q)` equal to the action of `g`.
* `g2dIso_all`: the operators exist when for `i ≠ j` the local condition `G2dLoc` holds in one of
  the two orders.
* **`g2d_g2cLoc`**: `G2dLoc C_i C_j` gives the local condition `G2cLoc` of the bundles: near every
  transition the maps `T_a` are given by a local strong bundle isomorphism, on `Y[0]` and on `Y[1]`,
  over the transition of the bases.
* **`g2d_g2cData`**: the input `G2cData` of the construction of the strong bundle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {κ : Type*} {Ψ : κ → (gwSub Ob hfin).Uniformizer} {Φ : GwIsoFormFam}
  (C : ∀ i, G2dCh (Ψ i) Φ)

/-- **Operators over all transitions**, from the local condition in one order for `i ≠ j`. -/
theorem g2dIso_all (H : ∀ i j, i ≠ j → G2dLoc (C i) (C j) ∨ G2dLoc (C j) (C i)) (i j : κ)
    (h : (Ψ i).Trans (Ψ j)) : G2dIso (C i) (C j) h := by
  by_cases hij : i = j
  · subst hij
    exact .self _ h
  · rcases H i j hij with h1 | h1
    · exact h1.iso h
    · have h2 := (h1.iso h.inv).symm
      rwa [TransitionSet.inv_inv] at h2

variable (HI : ∀ i j (h : (Ψ i).Trans (Ψ j)), G2dIso (C i) (C j) h)

/-- **The map `T_h : L_i(s h) → L_j(t h)`.** -/
def g2dTh (i j : κ) (h : (Ψ i).Trans (Ψ j)) :
    (C i).data.rep.L h.src →L[ℝ] (C j).data.rep.L h.tgt :=
  ((((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] gwIsoFB_F Φ) :
      Φ.X 0 →L[ℝ] gwIsoFB_F Φ).comp (((HI i j h).choose 0).comp
    ((ContinuousLinearEquiv.ulift : gwIsoFB_F Φ ≃L[ℝ] Φ.X 0) : gwIsoFB_F Φ →L[ℝ] Φ.X 0))).comp
      ((C i).data.rep.L h.src).subtypeL).codRestrict _ fun v =>
    ((HI i j h).choose_spec.choose_spec.1 v.1.down v.2).1

/-- **`h^* σ(T_h v) = σ(v)`.** -/
theorem g2dTh_rel (i j : κ) (h : (Ψ i).Trans (Ψ j)) (v : (C i).data.rep.L h.src) :
    G2dRel h.mor.1 ((C i).sg h.src v.1.down) ((C j).sg h.tgt (g2dTh C HI i j h v).1.down) :=
  ((HI i j h).choose_spec.choose_spec.1 v.1.down v.2).2.2

/-- **`T_h v` is determined by `h^* σ(T_h v) = σ(v)`.** -/
theorem g2dTh_eq {i j : κ} {h : (Ψ i).Trans (Ψ j)} {v : (C i).data.rep.L h.src} {w : Φ.X 0}
    (hw : w ∈ gwIsoFB_L Φ ((C j).a h.tgt).down.1)
    (hr : G2dRel h.mor.1 ((C i).sg h.src v.1.down) ((C j).sg h.tgt w)) :
    (g2dTh C HI i j h v : gwIsoFB_F Φ) = ULift.up w :=
  ULift.ext _ _ ((C j).sg_inj h.tgt _ (g2dTh C HI i j h v).2 _ hw
    ((g2dTh_rel C HI i j h v).unique hr))

/-- **The cocycle of the pull-back of forms.** -/
def g2dCoc : G2cCocycle fun i => (C i).data where
  T := g2dTh C HI
  T_comp i j k a b h v w hw := by
    refine g2dTh_eq C HI (g2dTh C HI j k a w).2 ?_
    have h1 := g2dTh_rel C HI i j b v
    have h2 := g2dTh_rel C HI j k a w
    have h3 : (C j).sg b.tgt (g2dTh C HI i j b v).1.down = (C j).sg a.src w.1.down := by
      rw [hw, h]
    rw [h3] at h1
    exact G2dRel.comp_sub (TransitionSet.mor_composable_of_src_eq_tgt h) h1 h2
  T_hat i g q v := by
    refine (g2dTh_eq C HI (w := (C i).act g 0 v.1.down) ?_ ((C i).sg_rel g q _ v.2)).trans rfl
    change _ ∈ gwIsoFB_L Φ ((C i).a (g • q)).down.1
    rw [(C i).a_smul]
    exact (C i).act_mem g q _ v.2

theorem g2dCoc_T (i j : κ) (h : (Ψ i).Trans (Ψ j)) : (g2dCoc C HI).T i j h = g2dTh C HI i j h := rfl

/-- **`h^* σ(T_h v) = σ(v)`.** -/
theorem g2dCoc_rel (i j : κ) (h : (Ψ i).Trans (Ψ j)) (v : (C i).data.rep.L h.src) :
    G2dRel h.mor.1 ((C i).sg h.src v.1.down)
      ((C j).sg h.tgt ((g2dCoc C HI).T i j h v).1.down) := g2dTh_rel C HI i j h v

/-- **`T_h v` is the only vector of `L_j(t h)` with this property.** -/
theorem g2dCoc_eq {i j : κ} {h : (Ψ i).Trans (Ψ j)} {v : (C i).data.rep.L h.src} {w : Φ.X 0}
    (hw : w ∈ gwIsoFB_L Φ ((C j).a h.tgt).down.1)
    (hr : G2dRel h.mor.1 ((C i).sg h.src v.1.down) ((C j).sg h.tgt w)) :
    ((g2dCoc C HI).T i j h v : gwIsoFB_F Φ) = ULift.up w := g2dTh_eq C HI hw hr

/-- **The local condition of the bundles.** -/
theorem g2d_g2cLoc {I : G1ycInv Ψ ℂˣ}
    (hI : ∀ i j (a : (Ψ i).Trans (Ψ j)), I.lam i j a = g1ye_lamT a)
    {i j : κ} (H : G2dLoc (C i) (C j)) : G2cLoc I (g2dCoc C HI) i j := by
  intro h
  obtain ⟨U, U', f, g, c, b, B, S, S', hU, hfg, hc, hb, hB, hbB, hS, hS', ha⟩ := H h
  have hops : ∀ q ∈ U, (∀ ξ ∈ gwIsoFB_L Φ ((C i).a q).down.1,
      (S (b q)) 0 ξ ∈ gwIsoFB_L Φ ((C j).a (f q)).down.1 ∧ (S' (b q)) 0 ((S (b q)) 0 ξ) = ξ) ∧
      ∀ ξ ∈ gwIsoFB_L Φ ((C j).a (f q)).down.1,
        (S' (b q)) 0 ξ ∈ gwIsoFB_L Φ ((C i).a q).down.1 ∧ (S (b q)) 0 ((S' (b q)) 0 ξ) = ξ := by
    intro q hq
    obtain ⟨a, h1, h2, -, h3, h4⟩ := ha q hq
    rw [h1, h2] at h3 h4
    exact ⟨fun ξ hξ => ⟨(h3 ξ hξ).1, (h3 ξ hξ).2.1⟩, h4⟩
  have hb' : (Ψ j).P.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) (b ∘ g) U' :=
    MPolyfold.IsScSmoothOn.comp hb hfg.isScSmoothOn_inv hfg.mapsTo_inv
  have L := g2d_locIso (C i).a_smooth (C j).a_smooth hfg hb hB hbB hS hb' hB
    (fun q' hq' => hbB (hfg.mapsTo_inv hq')) hS'
    (fun q hq ξ hξ => by
      rw [comp_apply, hfg.left_inv q hq]; exact (hops q hq).1 ξ hξ)
    (fun q hq ξ hξ => by
      rw [comp_apply, hfg.left_inv q hq]; exact (hops q hq).2 ξ hξ)
  refine ⟨U, f, c, _, hU, hfg.image_eq.symm ▸ L, hc, fun q hq => ?_⟩
  obtain ⟨a, h1, h2, h3, h4⟩ := ha q hq
  refine ⟨a, h1, h2, (hI i j a).trans h3, fun y hy => ?_⟩
  have hyq : g2dp Φ (C i).a y = q := Eq.trans hy h1
  have hx : g2dx Φ y ∈ gwIsoFB_L Φ ((C i).a a.src).down.1 := by
    have := g2dx_mem Φ y
    rwa [hyq, ← h1] at this
  have h5 := h4.1 _ hx
  refine Eq.trans ?_ (g2dCoc_eq C HI (v := (C i).data.fiber a.src ⟨y, hy⟩) h5.1 h5.2.2).symm
  refine congrArg ULift.up ?_
  refine (g2dMap_x (T := fun q => S (b q)) ?_).trans ?_
  · rw [hyq]
    have := h5.1
    rwa [h2] at this
  · rw [hyq]

/-- **The input of the construction of the strong bundle.** -/
theorem g2d_g2cData {I : G1ycInv Ψ ℂˣ}
    (hI : ∀ i j (a : (Ψ i).Trans (Ψ j)), I.lam i j a = g1ye_lamT a) (hD : G1ycData Ψ I)
    (H : ∀ i j, i ≠ j → G2dLoc (C i) (C j) ∨ G2dLoc (C j) (C i)) :
    G2cData I (g2dCoc C (g2dIso_all C H)) :=
  ⟨hD, fun i j hij => (H i j hij).imp (g2d_g2cLoc C _ hI) (g2d_g2cLoc C _ hI)⟩

end GWMemoir
