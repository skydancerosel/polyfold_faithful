import GWMemoir.P1OrjL2

/-!
# The fibre maps between the reading along the identity and the reading along `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), §3.6 (p. 93),
Theorem 2.55 and Lemma 3.17, for the target `S²`.

* `p1ollRd u η ζ = Γ(ex(u, η), u)⁻¹ ζ`: the reading along `u` of a form along `ex(u, η)`;
  `p1ollRd_anti`: it is anti-linear along `u`;
* **`p1oll_change`**: let `ξ_v` be sections along the identity whose blocks are sc-smooth in the
  variable `v`, and let `M ex(z, ξ_v(z))` be near `v₀` in the hemisphere of `u(χ⁻¹ z)`.  Then there
  are fibre maps, sc-smooth in all variables on `[0]` and on `[1]`, between the forms along the
  identity and the forms along `u`, which carry `(dM Γ_ξ)⁻¹ (χ⁻¹)^*ζ` to `Γ(ex(u, η), u)⁻¹ ζ`
  and back whenever `M ex(z, ξ_v(z)) = ex(u(χ⁻¹ z), η(χ⁻¹ z))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The reading along `u` -/

/-- **The reading along `u`** of a form along `ex(u, η)`. -/
def p1ollRd (u : S2 → S2) (η : Section E2 sphere3) (ζ : Form E2 sphere3) : Form E2 sphere3 :=
  p1bvMl (fun y => Ring.inverse (ncM_localAddition.transport jStd (u y) (η y))) ζ

lemma p1oll_tr_inv (a : S2) (v w : E2) : ncM_localAddition.transport jStd a v
    (Ring.inverse (ncM_localAddition.transport jStd a v) w) = w :=
  congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.mul_inverse_cancel _ (p1bvg_isUnit_transport a v))

lemma p1oll_inv_tr (a : S2) (v w : E2) : Ring.inverse (ncM_localAddition.transport jStd a v)
    (ncM_localAddition.transport jStd a v w) = w :=
  congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.inverse_mul_cancel _ (p1bvg_isUnit_transport a v))

/-- `Γ⁻¹` is complex linear. -/
lemma p1oll_inv_J (a : S2) (v w : E2) : Ring.inverse (ncM_localAddition.transport jStd a v)
    (jStd.J (ncM_localAddition.ex ⟨a, v⟩) w) =
      jStd.J a (Ring.inverse (ncM_localAddition.transport jStd a v) w) := by
  have h : ∀ x : E2, ncM_localAddition.transport jStd a v (jStd.J a x) =
      jStd.J (ncM_localAddition.ex ⟨a, v⟩) (ncM_localAddition.transport jStd a v x) := fun x =>
    congrArg (fun T : E2 →L[ℝ] E2 => T x) (ncM_localAddition.transport_comp_J jStd a v)
  have h1 := h (Ring.inverse (ncM_localAddition.transport jStd a v) w)
  rw [p1oll_tr_inv] at h1
  rw [← h1, p1oll_inv_tr]

/-- **The reading along `u` is anti-linear along `u`.** -/
theorem p1ollRd_anti {u : S2 → S2} {η : Section E2 sphere3} {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
      (ncM_localAddition.ex ⟨u y, η y⟩) y) :
    IsAntiOff jStd sphere3 u (p1ollRd u η ζ) := by
  intro y _
  change S2 at y
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have h3 : jStd.J (ncM_localAddition.ex ⟨u y, η y⟩) (ζ y v) = -(ζ y (jStdMap y v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (hz y)
  change jStd.J (u y) (Ring.inverse (ncM_localAddition.transport jStd (u y) (η y)) (ζ y v)) =
    -(Ring.inverse (ncM_localAddition.transport jStd (u y) (η y)) (ζ y (jStdMap y v)))
  rw [← p1oll_inv_J, h3, map_neg]

/-! ## 2. The two fibre maps -/

section Change

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (χ : S2D) (p : p1Conf3)
  {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A') (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- The multiplier from the identity to `u` in `ℝ³`, at `χ(y)`. -/
lemma p1oll_pt_out {ξ η : Section E2 sphere3} {y : S2}
    (he : p1Mob p (ncM_localAddition.ex ⟨ncMU (χ y), ξ (χ y)⟩) =
      ncM_localAddition.ex ⟨u y, η y⟩) (w : E2) :
    retrD (u y) (p1ollNo (p1MobAut p) (u y) (χ y)
        (ncM_localAddition.ex ⟨ncMU (χ y), ξ (χ y)⟩) (incD (χ y) w)) =
      Ring.inverse (ncM_localAddition.transport jStd (u y) (η y)) (p1bvLS p ξ (χ y) w) := by
  have h := p1oll_No_incD (g := p1MobAut p) (a := u y) (z := χ y) (v := η y) (x := ξ (χ y)) he w
  refine (congrArg (retrD (u y)) h).trans ?_
  rw [retrD_incD]
  rfl

/-- The multiplier from `u` to the identity in `ℝ³`, at `z`. -/
lemma p1oll_pt_in {ξ η : Section E2 sphere3} {z : S2} {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (he : p1Mob p (ncM_localAddition.ex ⟨ncMU z, ξ z⟩) =
      ncM_localAddition.ex ⟨u (χ.symm z), η (χ.symm z)⟩) (w : E2) :
    retrD z (p1ollNi (p1MobAut p) (u (χ.symm z)) z (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)
        (incD (u (χ.symm z)) (Ring.inverse (ncM_localAddition.transport jStd (u (χ.symm z))
          (η (χ.symm z))) w))) = Ki z w := by
  have h := p1oll_Ni_incD (g := p1MobAut p) (a := u (χ.symm z)) (z := z) (v := η (χ.symm z))
    (x := ξ z) he (Ring.inverse (ncM_localAddition.transport jStd (u (χ.symm z))
          (η (χ.symm z))) w)
  refine (congrArg (retrD z) h).trans ?_
  rw [retrD_incD, p1oll_tr_inv]
  have h1 : w = (p1MobAut p).d (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)
      (ncM_localAddition.transport jStd (ncMU z) (ξ z) (Ki z w)) :=
    (congrArg (fun T : E2 →L[ℝ] E2 => T w) (hK z)).symm
  have h2 := (p1MobAut p).dψ_d (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)
    (ncM_localAddition.transport jStd (ncMU z) (ξ z) (Ki z w))
  rw [← h1] at h2
  have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut p).ψ
      (ncM_ex ⟨u (χ.symm z), η (χ.symm z)⟩) w =
        ncM_localAddition.transport jStd (ncMU z) (ξ z) (Ki z w) := by
    refine Eq.trans ?_ h2
    exact congrArg (fun q => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut p).ψ q w) he.symm
  exact (congrArg _ h3).trans (p1oll_inv_tr z (ξ z) (Ki z w))

/-- **The change of the reading as fibre maps**, near `v₀`. -/
theorem p1oll_change {G : Set ((parDom V W) 0)} (hG : IsOpen G) {v₀ : (parDom V W) 0} (hv₀ : v₀ ∈ G)
    {S : (parDom V W) 0 → (blocks A' δs h0s hmonos) 0}
    (hS : IsScSmooth (E := parDom V W) (F := blocks A' δs h0s hmonos) G S)
    {ξ₀ : Section E2 sphere3} (hc₀ : IsContSection ncMU ξ₀)
    (hr₀ : IsRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) ξ₀ (S v₀))
    (hh : ∀ z : S2, p1Mob p (ncM_localAddition.ex ⟨ncMU z, ξ₀ z⟩) ∈ ncM_hemi (u (χ.symm z))) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ v₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ (Ao : (parDom V W) 0 → (s2FibSc jStd hA' δs h0s hmonos) 0 →L[ℝ]
          (S2DegLin.s2FibSc jStd hu hA δ h0 hmono) 0)
        (Bo : (parDom V W) 0 → (S2DegLin.s2FibSc jStd hu hA δ h0 hmono) 0 →L[ℝ]
          (s2FibSc jStd hA' δs h0s hmonos) 0), P1BvFib G' Ao ∧ P1BvFib G' Bo ∧
      ∀ v ∈ G', ∀ ξ η : Section E2 sphere3, IsContSection ncMU ξ →
        IsRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) ξ (S v) →
        (∀ z : S2, p1Mob p (ncM_localAddition.ex ⟨ncMU z, ξ z⟩) =
          ncM_localAddition.ex ⟨u (χ.symm z), η (χ.symm z)⟩) →
        ∀ Ki : S2 → E2 →L[ℝ] E2,
          (∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) →
        ∀ ζ : Form E2 sphere3,
          (IsAntiOff jStd sphere3 u (p1ollRd u η ζ) → ∀ w : (s2FibSc jStd hA' δs h0s hmonos) 0,
            IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
              (p1bu1Mz Ki (zwPull χ.symm ζ)) w.1 →
            IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (p1ollRd u η ζ) (Ao v w).1) ∧
          (IsAntiOff jStd sphere3 ncMU (p1bu1Mz Ki (zwPull χ.symm ζ)) →
            ∀ w : (S2DegLin.s2FibSc jStd hu hA δ h0 hmono) 0,
            IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (p1ollRd u η ζ) w.1 →
            IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
              (p1bu1Mz Ki (zwPull χ.symm ζ)) (Bo v w).1) := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto A' rfl
  have hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z : S2 => u (χ.symm z) :=
    ContMDiff.comp (g := (u : S2 → S2)) hu χ.symm.contMDiff
  -- the coefficients
  let l₀ : Fin 1 → ℝ := fun _ => 1
  have hl₀ : l₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨k₁, k₂, ε, hε, hcoef⟩ := p1oll_exists_coefs hA' (p1MobAut p) hc hc₀ hl₀ hh
  -- the fixed operators
  have hF' : FormsDense jStd A' δs h0s hmonos := ncM_formsDense δs h0s hmonos jStd A' hA'
  have hFu : FormsDense jStd A δ h0 hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto hu jStd A hA δ h0 hmono
  obtain ⟨P', hP'⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    A' hA' δs h0s hmonos hF'
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto hu jStd
    A hA δ h0 hmono hFu
  obtain ⟨I', hI'⟩ := p1oll_inc_op contMDiff_ncMU A' hA' δs h0s hmonos A' δs h0s hmonos
  obtain ⟨R', hR'⟩ := p1oll_ret_op contMDiff_ncMU A' hA' δs h0s hmonos A' δs h0s hmonos
  obtain ⟨I, hI⟩ := p1oll_inc_op hu A hA δ h0 hmono A' δs h0s hmonos
  obtain ⟨R, hR⟩ := p1oll_ret_op hu A hA δ h0 hmono A' δs h0s hmonos
  obtain ⟨F, hF⟩ := p1bvg_exists_pull (p1nsCst E3 A') χ δs h0s hmonos
  obtain ⟨F', hF''⟩ := p1bvg_exists_pull (p1nsCst E3 A') χ.symm δs h0s hmonos
  -- the neighbourhood
  have hSc : ContinuousOn S G := hS.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G ∩ S ⁻¹' {w | ‖w - S v₀‖ * (s2SupK A' + 1) < ε} with hG'
  have hG'o : IsOpen G' := hSc.isOpen_inter_preimage hG
    (isOpen_lt ((continuous_id.sub continuous_const).norm.mul continuous_const) continuous_const)
  have hv₀' : v₀ ∈ G' := ⟨hv₀, by
    change ‖S v₀ - S v₀‖ * _ < ε
    rw [sub_self, norm_zero, zero_mul]; exact hε⟩
  have hG'G : G' ⊆ G := inter_subset_left
  have hdG : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hm : IsScSmooth (E := parDom V W) (F := p1buCX A' 1 δs h0s hmonos) G'
      fun v => (l₀, S v) := by
    have h1 : IsScSmooth (E := parDom V W) (F := ScBanach.const (Fin 1 → ℝ)) G' fun _ => l₀ :=
      UntamedCorner.isScSmooth_const hdG ((ScScale.mem_smooth_iff _).2
        fun m => ⟨l₀, by rw [ScBanach.const_toBase]⟩)
    exact h1.scPair hdG (hS.of_subset hdG hG'G)
  -- the two maps
  refine ⟨G', hG'o, hv₀', hG'G,
    fun v => (P 0).comp ((R 0).comp ((F 0).comp
      ((p1buC_clm k₁ hA' GS δs h0s hmonos ((l₀, S v) : (p1buCX A' 1 δs h0s hmonos) 0)).comp
        ((I' 0).comp (p1ncbIncl hF' 0))))),
    fun v => (P' 0).comp ((R' 0).comp
      ((p1buC_clm k₂ hA' GS δs h0s hmonos ((l₀, S v) : (p1buCX A' 1 δs h0s hmonos) 0)).comp
        ((F' 0).comp ((I 0).comp (p1ncbIncl hFu 0))))), ?_, ?_, ?_⟩
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o (P1BvFib.op hG'o R)
      (P1BvFib.comp hG'o (P1BvFib.op hG'o F) (P1BvFib.comp hG'o
        (P1BvFib.coef k₁ hA' GS δs h0s hmonos hG'o hm)
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I') (P1BvFib.op hG'o (p1ncbIncl hF'))))))
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P') (P1BvFib.comp hG'o (P1BvFib.op hG'o R')
      (P1BvFib.comp hG'o (P1BvFib.coef k₂ hA' GS δs h0s hmonos hG'o hm)
        (P1BvFib.comp hG'o (P1BvFib.op hG'o F')
          (P1BvFib.comp hG'o (P1BvFib.op hG'o I) (P1BvFib.op hG'o (p1ncbIncl hFu))))))
  intro v hv ξ η hcξ hrξ he Ki hK ζ
  have hcf := hcoef l₀ ξ (by rw [sub_self, norm_zero]; exact hε)
    fun i p hp => p1bv_near hcξ hc₀ hrξ hr₀ hv.2 i hp
  refine ⟨fun hanti w hw => ?_, fun hanti w hw => ?_⟩
  · have f1 := hI' _ _ hw
    have f2 := p1oll_coef_rep (hA := hA') (G := GS) hrξ l₀
      (L := fun z : S2 => p1ollNo (p1MobAut p) (u (χ.symm z)) z
        (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)) (fun i p hp => (hcf i p hp).1) f1
    have f3 := hR _ _ (hF _ _ f2)
    have e : p1bvMl (fun y => retrD (u y)) (zwPull χ (p1bvMl (fun z : S2 =>
        p1ollNo (p1MobAut p) (u (χ.symm z)) z (ncM_localAddition.ex ⟨ncMU z, ξ z⟩))
          (p1bvMl (fun y => incD (ncMU y)) (p1bu1Mz Ki (zwPull χ.symm ζ))))) = p1ollRd u η ζ := by
      refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
      have h1 := congrArg (fun φ : Form E2 sphere3 => φ y x) (p1bu1_pull_pull_symm χ ζ)
      have h2 := he (χ y)
      rw [χ.symm_apply_apply] at h2
      set x' : E2 := (zwPull χ.symm ζ : Form E2 sphere3) (χ y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ y x)
      have h3 : x' = ζ y x := h1
      change retrD (u y) (p1ollNo (p1MobAut p) (u (χ.symm (χ y))) (χ y)
        (ncM_localAddition.ex ⟨ncMU (χ y), ξ (χ y)⟩) (incD (χ y) (Ki (χ y) x'))) =
          Ring.inverse (ncM_localAddition.transport jStd (u y) (η y)) (ζ y x)
      rw [χ.symm_apply_apply, p1oll_pt_out χ p h2, ← h3]
      exact congrArg _ (congrArg (fun T : E2 →L[ℝ] E2 => T x') (hK (χ y)))
    replace f3 := (congrArg (fun r => IsFormRep (A := A) (δ := δ) (h0 := h0)
      (hmono := hmono) r _) e).mp f3
    have hmem := formsSub_le jStd A δ h0 hmono ⟨_, hanti, f3⟩
    exact (congrArg (fun r => IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ollRd u η ζ) r) (congrArg Subtype.val (hP _ hmem))).mpr f3
  · have f1 := hF'' _ _ (hI _ _ hw)
    have f2 := p1oll_coef_rep (hA := hA') (G := GS) hrξ l₀
      (L := fun z : S2 => p1ollNi (p1MobAut p) (u (χ.symm z)) z
        (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)) (fun i p hp => (hcf i p hp).2) f1
    have f3 := hR' _ _ f2
    have e : p1bvMl (fun y => retrD (ncMU y)) (p1bvMl (fun z : S2 =>
        p1ollNi (p1MobAut p) (u (χ.symm z)) z (ncM_localAddition.ex ⟨ncMU z, ξ z⟩))
          (zwPull χ.symm (p1bvMl (fun y => incD (u y)) (p1ollRd u η ζ)))) =
        p1bu1Mz Ki (zwPull χ.symm ζ) := by
      refine funext fun z : S2 => ContinuousLinearMap.ext fun x => ?_
      exact p1oll_pt_in χ p hK (he z) (ζ (χ.symm z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.symm z x))
    replace f3 := (congrArg (fun r => IsFormRep (A := A') (δ := δs) (h0 := h0s)
      (hmono := hmonos) r _) e).mp f3
    have hmem := formsSub_le jStd A' δs h0s hmonos ⟨_, hanti, f3⟩
    exact (congrArg (fun r => IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bu1Mz Ki (zwPull χ.symm ζ)) r) (congrArg Subtype.val (hP' _ hmem))).mpr f3

end Change

end GWMemoir
