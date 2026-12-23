import GWMemoir.P1Hs8

/-!
# The strong bundle over the smooth charts at every smooth map and its local comparison

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98) and
Proposition 3.39 (p. 98), over the good uniformizing families `Ψ_u(η) = (S², ex(u, η))` at the
smooth maps `u : S² → S²` of the class `[ℙ¹]` (`GWMemoir.P1Hs1`).

The bundle over `Ψ_u` is trivial, with fibre the `(0,1)`-forms along `u` of class `(2, δ₀)`; the
vector `v` over `η` represents the form `ζ` along `ex(u, η)` with `Γ(ex(u, η), u)⁻¹ ζ = v`
(`GWMemoir.P1ollMod`).

* **`p1hsB K hR d`**: the bundle chart with forms (`GWMemoir.P1zbB`), for every radius;
  **`p1hsB_good`**;
* **`p1hsB_loc`**: two such charts are comparable, with forms, for all centres, weights and radii;
* **`p1hsB_loc_nodal`**: such a chart and the nodal charts of the families of small size are
  comparable, with forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The bundle chart -/

/-- **The bundle chart over `Ψ_u`**: the trivial bundle with fibre the `(0,1)`-forms along `u`;
a vector over `η` represents a form along `ex(u, η)`. -/
def p1hsB (K : P1hsCen) {R : ℝ} (hR : 0 < R) (d : ℝ) : P1zbB d where
  O := p1ggcO K.C.W R
  P := p1ggcPoly K.C.W hR
  ob := p1hsMap K R d
  K := p1olbK K.C.W (p1olbFb K.C) R
  p := p1olbP K.C.W (p1olbFb K.C) R
  B := p1olbBun K.C hR
  Rep k ζ := P1ollMod K.C (p1olbP K.C.W (p1olbFb K.C) R k).down.1 (p1olbCo k)
    (p1hsMap K R d (p1olbP K.C.W (p1olbFb K.C) R k)) ζ

variable {K K' : P1hsCen} {R R' : ℝ} {hR : 0 < R} {hR' : 0 < R'} {d : ℝ}

theorem p1hsB_good : (p1hsB K hR d).Good where
  ex k := p1oll_mod_exists (p1hs_rep _) _
  uniq k k' h f ξ hk hk' := by
    have h1 : P1ollMod K.C ((p1hsB K hR d).p k').down.1 (p1olbCo k)
        (p1hsMap K R d ((p1hsB K hR d).p k')) (f.symm.φ.pullbackForm ξ) := by
      have h2 := P1ollMod.iso f hk
      rw [show (p1olbP K.C.W (p1olbFb K.C) R k).down.1 = ((p1hsB K hR d).p k').down.1 from
        congrArg (fun z : p1ggcO K.C.W R => z.down.1) h] at h2
      exact h2
    exact p1olbK_ext h (P1ollMod.uniq h1 hk')
  rigid x f := p1hs_haut K R d _ ⟨x, rfl⟩ f
  inj x y hi := ULift.ext _ _ (Subtype.ext (p1hsStable_of_iso hi.some))

/-! ## 2. The parameter of the fibre maps -/

section Par

variable (W : ScBanach)

lemma p1hs_univ_retract : IsScRetract (parDom ℝ W) (univ ×ˢ univ) (univ ×ˢ univ) := by
  rw [univ_prod_univ]; exact isScRetract_univ _

/-- The point `(0, x)` of the parameter space `ℝ ⊕ W`. -/
def p1hsBm (R : ℝ) (x : p1ggcO W R) :
    ULift.{1} ((univ : Set ℝ) ×ˢ (univ : Set (W 0)) : Set ((parDom ℝ W) 0)) :=
  ULift.up ⟨((0 : ℝ), x.down.1), mem_univ _, mem_univ _⟩

variable {W}

theorem p1hsBm_smooth {R : ℝ} (hR : 0 < R) {U : Set (p1ggcO W R)} (hU : IsOpen U) :
    (p1ggcPoly W hR).IsScSmoothOn
      (saUPolyR (p1hs_univ_retract W) ⟨((0 : ℝ), (0 : W 0)), mem_univ _, mem_univ _⟩)
        (p1hsBm W R) U := by
  have h : IsScSmooth (E := W) (F := parDom ℝ W) univ fun x : W 0 => ((0 : ℝ), x) :=
    (ScBanach.prodInrOp (ScBanach.const ℝ) W).isScSmooth (isScDomain_univ _)
  exact saC_isScSmoothOn_retract _ _ _ _ hU (isScDomain_univ _) h (fun _ _ => trivial)
    fun _ _ => rfl

end Par

/-! ## 3. Two smooth charts -/

/-- **One half of the comparison**: near `q` there are fibre maps from the forms along `u` to the
forms along `u'` which preserve the form represented. -/
theorem p1hsB_half (K K' : P1hsCen) {R R' : ℝ} (d : ℝ) {q : p1ggcO K.C.W R} {q' : p1ggcO K'.C.W R'}
    (hi : Nonempty ((p1hsMap K R d q).Iso (p1hsMap K' R' d q'))) :
    ∃ (G : Set ((parDom ℝ K.C.W) 0)) (T : (parDom ℝ K.C.W) 0 → (p1olbFb K.C) 0 →L[ℝ]
      (p1olbFb K'.C) 0), IsOpen G ∧ ((0 : ℝ), q.down.1) ∈ G ∧ P1BvFib G T ∧
      ∀ (x : p1ggcO K.C.W R) (x' : p1ggcO K'.C.W R'), ((0 : ℝ), x.down.1) ∈ G →
        ∀ (f : (p1hsMap K R d x).Iso (p1hsMap K' R' d x')) (w : (p1olbFb K.C) 0) (ζ : Form E2 _),
          P1ollMod K.C x.down.1 w (p1hsMap K R d x) ζ →
          P1ollMod K'.C x'.down.1 (T ((0 : ℝ), x.down.1) w) (p1hsMap K' R' d x')
            (f.symm.φ.pullbackForm ζ) := by
  have hS : IsScSmooth (E := parDom ℝ K.C.W) (F := K.C.W) univ Prod.snd :=
    ((ScBanach.const ℝ).prodSndOp K.C.W).isScSmooth (isScDomain_univ _)
  have hh : ∀ y : S2, p1hsU K.C q.down.1 y ∈ ncM_hemi (K'.C.u y) := fun y => by
    rw [p1hsStable_iso_iff.1 hi]; exact p1hsU_hemi _ _ _
  obtain ⟨G, hG, hq, -, T, hT, H⟩ := p1hs_change (V := ℝ) K.C K'.C (G := univ) isOpen_univ
    (v₀ := ((0 : ℝ), q.down.1)) (mem_univ _) hS hh
  refine ⟨G, T, hG, hq, hT, fun x x' hx f w ζ h => ?_⟩
  obtain ⟨φ, η, hc, hr, he, ha, hw⟩ := P1ollMod.iso f h
  obtain ⟨η', hc', hr', he'⟩ := p1oll_rep_any (p1hs_rep (K := K') (d := d) x') φ
  refine ⟨φ, η', hc', hr', he', ha, H _ hx η η' hc hr (fun y => (he y).trans (he' y).symm) _
    (p1ollRd_anti fun y => ?_) w hw⟩
  rw [he' y]
  exact ha y

lemma p1hs_pull_symm {α β : StableMap omS2 3 3 d} (f : α.Iso β) (ζ : Form E2 α.dom) :
    f.symm.symm.φ.pullbackForm (f.symm.φ.pullbackForm ζ) = ζ := by
  rw [← NodalSurface.Iso.pullbackForm_trans]
  exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => f.φ.φ.symm_apply_apply y) ζ

/-- **Two smooth charts are comparable, with forms**: for all centres, weights and radii. -/
theorem p1hsB_loc (K K' : P1hsCen) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (d : ℝ) :
    P1zbLoc (p1hsB K hR d) (p1hsB K' hR' d) := by
  intro q q' hi
  obtain ⟨V, τ, g, hVo, hq, hqq, hiso, hd⟩ := p1hs_loc K K' hR hR' d q q' hi
  obtain ⟨G, T, hG, hqG, hT, H⟩ := p1hsB_half K K' d hi
  obtain ⟨G', T', hG', hqG', hT', H'⟩ := p1hsB_half K' K d ⟨hi.some.symm⟩
  have hc : ContinuousOn τ V := hd.isScSmoothOn.continuousOn
  have hpc : ∀ (W : ScBanach) (r : ℝ), Continuous fun x : p1ggcO W r => ((0 : ℝ), x.down.1) :=
    fun W r => continuous_const.prodMk (continuous_subtype_val.comp continuous_uliftDown)
  set U : Set (p1ggcO K.C.W R) := (V ∩ τ ⁻¹' {x' | ((0 : ℝ), x'.down.1) ∈ G'}) ∩
    {x | ((0 : ℝ), x.down.1) ∈ G} with hU
  have hUo : IsOpen U := (hc.isOpen_inter_preimage hVo (hG'.preimage (hpc _ _))).inter
    (hG.preimage (hpc _ _))
  have hUV : U ⊆ V := fun x hx => hx.1.1
  have hdU : (p1ggcPoly K.C.W hR).IsScDiffeoOn (p1ggcPoly K'.C.W hR') τ g U (τ '' U) := by
    have h := hd.restrict hUo hUV
    rw [h.image_eq]; exact h
  have h₁ : ∀ x ∈ U, ∀ w, T' ((0 : ℝ), (τ x).down.1) (T ((0 : ℝ), x.down.1) w) = w :=
    fun x hx w => by
      obtain ⟨f⟩ := hiso x (hUV hx)
      obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (p1hs_rep (K := K) (d := d) x) w
      have h := H' (τ x) x hx.1.2 f.symm _ _ (H x (τ x) hx.2 f w ζ hζ)
      rw [p1hs_pull_symm f ζ] at h
      exact h.uniq hζ
  have h₂ : ∀ x ∈ U, ∀ w, T ((0 : ℝ), x.down.1) (T' ((0 : ℝ), (τ x).down.1) w) = w :=
    fun x hx w => by
      obtain ⟨f⟩ := hiso x (hUV hx)
      obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (p1hs_rep (K := K') (d := d) (τ x)) w
      have h := H x (τ x) hx.2 f _ _ (H' (τ x) x hx.1.2 f.symm w ζ hζ)
      have h' := (p1hs_pull_symm f.symm ζ) ▸ h
      exact h'.uniq hζ
  have hqm : ((0 : ℝ), (τ q).down.1) ∈ G' := hqq.symm ▸ hqG'
  let Θ : (p1hsB K hR d).K → (p1hsB K' hR' d).K :=
    p1hsTb (Ψ := p1ollUni (p1ggcPoly K.C.W hR)) (Ψ' := p1ollUni (p1ggcPoly K'.C.W hR'))
      (E := K.C.W) (E' := K'.C.W) (fun x => T (p1hsBm K.C.W R x).down.1) τ
  have hl : MBLocIso (p1hsB K hR d).B (p1hsB K' hR' d).B τ Θ U (τ '' U) :=
    p1hs_locIso_var (Ψ := p1ollUni (p1ggcPoly K.C.W hR))
      (Ψ' := p1ollUni (p1ggcPoly K'.C.W hR')) (E := K.C.W) (E' := K'.C.W)
      (b := p1hsBm K.C.W R) (b' := p1hsBm K'.C.W R') hdU
      (p1hsBm_smooth hR hUo) hG (fun x hx => hx.2) hT
      (p1hsBm_smooth hR' hdU.isOpen_target) hG' (by rintro _ ⟨x, hx, rfl⟩; exact hx.1.2) hT' h₁ h₂
  refine ⟨U, _, τ, Θ, ⟨⟨hq, hqm⟩, hqG⟩, hqq, hl,
    fun x hx => hiso x (hUV hx), fun x _ => ?_, fun k hk f => ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩⟩
  · exact p1hsTb_fib (Ψ := p1ollUni (p1ggcPoly K.C.W hR))
      (Ψ' := p1ollUni (p1ggcPoly K'.C.W hR')) (E := K.C.W) (E' := K'.C.W) _ τ x
  · exact H _ _ hk.2 f _ ξ hξ
  · have h := H' _ _ hk.1.2 f.symm _ ξ hξ
    have e : T' ((0 : ℝ), (τ ((p1hsB K hR d).p k)).down.1) (p1olbCo (Θ k)) = p1olbCo k :=
      h₁ _ hk _
    exact (congrArg (fun w => P1ollMod K.C ((p1hsB K hR d).p k).down.1 w
      (p1hsMap K R d ((p1hsB K hR d).p k)) (f.φ.pullbackForm ξ)) e).mp h

/-! ## 4. A smooth chart and the nodal charts -/

/-- The bundle over `Ψ_u` is the bundle at the centre `u`. -/
theorem p1hsB_to (K : P1hsCen) {R : ℝ} (hR : 0 < R) (d : ℝ) (q : (p1hsB K hR d).O) :
    P1zbTo (p1hsB K hR d) K.C hR id q := by
  refine ⟨univ, id, mem_univ _, ?_, fun x _ => ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl⟩,
    fun k _ ζ => Iff.rfl⟩
  have h : MBLocIso (p1olbBun K.C hR) (p1olbBun K.C hR) id id univ (id '' univ) := by
    rw [image_id]; exact MBLocIso.id _
  exact h

section Nodal

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X : P1zbFam} (hX : P1zbAdm σ X)
  (HX : P1zbIn X)

include S hX in
/-- **A smooth chart and a nodal chart of a family of small size are comparable, with forms.** -/
theorem p1hsB_loc_nodal {i : P1GIdx X.nN X.nT X.nC} (h : i ≠ .sm) (K : P1hsCen) {R : ℝ}
    (hR : 0 < R) : P1zbLoc (p1zbW X HX i) (p1hsB K hR p1zfd) := by
  intro q q' hi
  have aX := S.adm hX
  obtain ⟨V, τ, g, hVo, hqV, hqq, hiso, hd⟩ :=
    ((p1hs_loc_fam aX.charts K hR i).symm) q q' hi
  have hq : P1p12Gl X.F i q := p1hs_gl_of_iso (K := K) hi.some.symm
  refine p1zb_locAt_of_to (hR := hR) (τB := id) hVo hqV hqq hd.isScSmoothOn.continuousOn hiso ?_
    (p1hsB_to K hR p1zfd q')
  refine p1zb_to X.CF HX.choose HX.choose_spec X.hrN X.hrT X.hrC (S.hemi X hX.fit) hR i q h hq
    hqV hd fun y hy => ?_
  obtain ⟨f⟩ := hiso y hy
  exact p1zb_crep_iso f (p1hs_rep _)

end Nodal

end GWMemoir
