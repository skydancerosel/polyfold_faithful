import GWMemoir.P1Kt10
import GWMemoir.P1Kh6

/-!
# The levels of the fibres of the bundle of `(0,1)`-forms: general statements

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8): on level
`(m, k)`, `0 ≤ k ≤ m + 1`, the bundle `W` consists of the forms of class `(k + 2, δ_k)` along the maps
of class `(m + 3, δ_m)`.

* `p1kt_base_inv`, `p1kt_trs_act`: twists of maps and of the transports in the class `K`;
* `P1ktW d r δ X u Lv Rep`: for every form `ζ` of class `(2, d)` along `u` which the vector `v`
  represents, the condition `Lv v` holds if and only if `ζ` is of class `(r, δ)`; the changes of the
  marked points, of the map and of the object;
* **`p1kt_val_level`**: this holds for the relation "the blocks of `v` represent `𝓛⁻¹ ζ`" and the level
  `k` of the blocks; `p1kt_act_level`: the change by a twist;
* **`p1kt_iso_dl`**: a local strong bundle isomorphism preserves the double filtration `Y_{m,k}`,
  `k ≤ m + 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

/-! ## 1. Twists in the class `K` -/

section Sphere

variable {K : ℕ} [Fact (3 ≤ K)] {κ : S2 → p1Conf3} {u : S2 → S2} {z : S2}

instance p1ktKr_self : P1ktKr K K := ⟨le_trans (by norm_num) (Fact.out : 3 ≤ K), le_rfl⟩

/-- The coordinates of `(κ, u)` are of class `K`. -/
lemma p1kt_hloc_coord (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1ktwU K u z) :
    SobInvHloc K (fun y => p1MCoord (κ y, u y)) z := by
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 × E3 × E3 × E3) ∞ fun y => p1MCoord (κ y, y) :=
    contMDiff_p1MCoord.comp (hκ.prodMk contMDiff_id)
  have h2 := p1ktw_comp (p1wi_pair (p1wi_hloc_contMDiff (k := K) (y := z) h1) hu)
    (T := fun q : (E3 × E3 × E3 × E3) × E3 => (q.1.1, q.1.2.1, q.1.2.2.1, q.2))
    (Eventually.of_forall fun q => ContDiff.contDiffAt (by fun_prop))
  exact h2.congr (Eventually.of_forall fun _ => rfl)

/-- A smooth function of the coordinates is of class `K`. -/
lemma p1kt_hloc_fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1ktwU K u z) {T : E3 × E3 × E3 × E3 → E}
    (hT : ∀ᶠ q in 𝓝 (p1MCoord (κ z, u z)), ContDiffAt ℝ ∞ T q) :
    SobInvHloc K (fun y => T (p1MCoord (κ y, u y))) z := by
  refine p1ktw_comp (p1kt_hloc_coord hκ hu) (T := T) ?_
  simp only [Function.comp_apply, extChartAt_to_inv]
  exact hT

theorem p1kt_U_mob (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1ktwU K u z) :
    P1ktwU K (fun y => p1Mob (κ y) (u y)) z :=
  p1kt_hloc_fun (T := p1MFq) hκ hu ((p1ht_den_near _ _).mono fun _ h => contDiffAt_p1MFq h)

theorem p1kt_U_inv (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1ktwU K u z) :
    P1ktwU K (fun y => p1MobInv (κ y) (u y)) z :=
  p1kt_hloc_fun (T := p1MGq) hκ hu ((p1ht_iden_near _ _).mono fun _ h => contDiffAt_p1MGq h)

/-- **The derivatives of a smooth family of Möbius maps are of class `K`.** -/
theorem p1kt_L_mob (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1ktwU K u z) :
    P1ktwL K u (fun y => p1Mob (κ y) (u y)) (fun y => (p1MobAut (κ y)).d (u y)) z := by
  have h := p1kt_hloc_fun (T := fun q => (fderiv ℝ p1htPhi4 q).comp p1htIn4) hκ hu
    ((p1ht_Phi_near _ _).mono fun q h =>
      (h.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_comp contDiffAt_const)
  exact p1wi_hloc_congr h (Eventually.of_forall fun y => (p1ht_hat_mob (κ y) (u y)).symm)

end Sphere

section Comp

variable {K : ℕ} [Fact (3 ≤ K)] {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S}
  (hC : P1WiComps c) {κ : X.S → p1Conf3} {u : X.S → S2} (hκ : P1htAdm c κ)
include hC hκ

/-- The twisted map is of the class of the map. -/
theorem p1kt_base_act (hu : P1ktwBase K c u) : P1ktwBase K c fun y => p1Mob (κ y) (u y) := by
  have hk : Continuous κ := p1ht_adm_cont hC hκ
  have hu' : Continuous u := hu.cont
  have hp : Continuous fun y => ((κ y, u y) : p1Conf3 × S2) := hk.prodMk hu'
  have hc : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      fun y => ((κ y, u y) : p1Conf3 × S2)) := p1ht_mob_cont.comp hp
  refine ⟨hc,
    fun w z hz => p1kt_U_mob (hκ.smooth w) (hu.reg w z hz), fun w z hz ψ hψ hs h0 => ?_⟩
  obtain ⟨c₀, h⟩ := p1ht_adm_node hC hκ hz
  have h1 : P1ktwV K (fun y => (p1Mob c₀ (u (c w y)) : E3)) z :=
    fun ψ hψ hs h0 => (hu.map (contMDiff_p1Mob_left c₀)).node w z hz ψ hψ hs h0
  exact h1.congr (g := fun y => (p1Mob (κ (c w y)) (u (c w y)) : E3))
    (h.mono fun y hy => by simp only [hy]) ψ hψ hs h0

theorem p1kt_base_inv (hu : P1ktwBase K c u) : P1ktwBase K c fun y => p1MobInv (κ y) (u y) := by
  have hk : Continuous κ := p1ht_adm_cont hC hκ
  have hu' : Continuous u := hu.cont
  have hp : Continuous fun y => ((κ y, u y) : p1Conf3 × S2) := hk.prodMk hu'
  have hc : Continuous ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      fun y => ((κ y, u y) : p1Conf3 × S2)) := p1ht_inv_cont.comp hp
  refine ⟨hc,
    fun w z hz => p1kt_U_inv (hκ.smooth w) (hu.reg w z hz), fun w z hz ψ hψ hs h0 => ?_⟩
  obtain ⟨c₀, h⟩ := p1ht_adm_node hC hκ hz
  have h1 : P1ktwV K (fun y => (p1MobInv c₀ (u (c w y)) : E3)) z :=
    fun ψ hψ hs h0 => (hu.map (contMDiff_p1MobInv_left c₀)).node w z hz ψ hψ hs h0
  exact h1.congr (g := fun y => (p1MobInv (κ (c w y)) (u (c w y)) : E3))
    (h.mono fun y hy => by simp only [hy]) ψ hψ hs h0

/-- **`y ↦ d(M_{κ(y)})_{u(y)}` is of class `K`.** -/
theorem p1kt_trs_act (hu : P1ktwBase K c u) :
    P1ktwTrs K c u (fun y => p1Mob (κ y) (u y)) fun y => (p1MobAut (κ y)).d (u y) := by
  refine ⟨fun w z hz => p1kt_L_mob (hκ.smooth w) (hu.reg w z hz), fun w z hz => ?_⟩
  obtain ⟨c₀, h⟩ := p1ht_adm_node hC hκ hz
  refine P1ktwV.congr ((p1ktw_trs_d (p1MobAut c₀) hu).node w z hz) (h.mono fun y hy => ?_)
  change p1wiHat (u (c w y)) (p1Mob c₀ (u (c w y))) ((p1MobAut c₀).d (u (c w y))) =
    p1wiHat (u (c w y)) (p1Mob (κ (c w y)) (u (c w y))) ((p1MobAut (κ (c w y))).d (u (c w y)))
  rw [hy]

end Comp

section Tw

variable {K : ℕ} [Fact (3 ≤ K)] {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S}

/-- The untwisted map is of the class of the twisted map. -/
lemma p1kt_untw (hC : P1WiComps c) {κ : X.S → p1Conf3} (hκ : P1htAdm c κ) {u : X.S → S2}
    (h : P1ktwBase K c fun y => p1Mob (κ y) (u y)) : P1ktwBase K c u := by
  have h1 := p1kt_base_inv hC hκ h
  have e : (fun y => p1MobInv (κ y) (p1Mob (κ y) (u y))) = u :=
    funext fun y => p1MobInv_p1Mob _ _
  rwa [e] at h1

end Tw

/-! ## 2. The level of a vector and the class of the form -/

section Lev

variable {L : Type*} {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {d δ : ℝ} {r : ℕ}
  {Lv : L → Prop} {Rep : L → Form E2 X → Prop}

/-- **The level of a vector and the class of the form.**  For every `v` and every form `ζ` of class
`(2, d)` along `u` which `v` represents, `Lv v` holds if and only if `ζ` is of class `(r, δ)`. -/
def P1ktW (d : ℝ) (r : ℕ) (δ : ℝ) {m : ℕ} (X : NodalSurface m) (u : X.S → S2) (Lv : L → Prop)
    (Rep : L → Form E2 X → Prop) : Prop :=
  ∀ v ζ, P1WiClass X u d ζ → Rep v ζ → (Lv v ↔ P1ktForm r X u δ ζ)

lemma P1ktW.congr {Rep' : L → Form E2 X → Prop} (h : P1ktW d r δ X u Lv Rep)
    (e : ∀ v ζ, Rep' v ζ → Rep v ζ) : P1ktW d r δ X u Lv Rep' := fun v ζ h1 h2 =>
  h v ζ h1 (e v ζ h2)

lemma P1ktW.fib {M : Type*} (h : P1ktW d r δ X u Lv Rep) (e : M → L) :
    P1ktW d r δ X u (fun v => Lv (e v)) fun v => Rep (e v) := fun v => h (e v)

/-- The class does not depend on the marked points. -/
lemma p1kt_form_set {n : ℕ} (z : Fin n → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p)
    {ζ : Form E2 X} : P1ktForm r (X.setMarked z hz hzn) u δ ζ ↔ P1ktForm r X u δ ζ :=
  ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
    fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩

lemma p1kt_form_forget {n : ℕ} (ι : Fin n ↪ Fin m) {ζ : Form E2 X} :
    P1ktForm r (X.forgetMarked ι) u δ ζ ↔ P1ktForm r X u δ ζ :=
  ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
    fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩

lemma P1ktW.set (h : P1ktW d r δ X u Lv Rep) {n : ℕ} (z : Fin n → X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) : P1ktW d r δ (X.setMarked z hz hzn) u Lv Rep :=
  fun v ζ h1 h2 => (h v ζ (p1kt_form_two.1 ((p1kt_form_set z hz hzn).1 (p1kt_form_two.2 h1))) h2).trans
    (p1kt_form_set z hz hzn).symm

lemma P1ktW.forget (h : P1ktW d r δ X u Lv Rep) {n : ℕ} (ι : Fin n ↪ Fin m) :
    P1ktW d r δ (X.forgetMarked ι) u Lv Rep :=
  fun v ζ h1 h2 => (h v ζ (p1kt_form_two.1 ((p1kt_form_forget ι).1 (p1kt_form_two.2 h1))) h2).trans
    (p1kt_form_forget ι).symm

/-- The nodal sphere `sphTree2.X` and `twoSpheres`. -/
lemma p1kt_form_sph {u : S22 → S2} {ζ : Form E2 sphTree2.X} :
    P1ktForm r twoSpheres u δ ζ ↔ P1ktForm r sphTree2.X u δ ζ := by
  have hn : ∀ x : S22, x ∈ sphTree2.X.nodalPts ↔ x ∈ twoSpheres.nodalPts := fun x => by
    rw [p1nb_nodalPts]; exact Iff.rfl
  constructor
  · exact fun h => ⟨fun x hx => h.anti x fun hx' => hx ((hn x).2 hx'),
      fun x hx => h.reg x fun hx' => hx ((hn x).2 hx'),
      fun x hx => h.cont x fun hx' => hx ((hn x).2 hx'), fun x hx => h.node x ((hn x).1 hx),
      fun x hx => h.zero x ((hn x).1 hx)⟩
  · exact fun h => ⟨fun x hx => h.anti x fun hx' => hx ((hn x).1 hx'),
      fun x hx => h.reg x fun hx' => hx ((hn x).1 hx'),
      fun x hx => h.cont x fun hx' => hx ((hn x).1 hx'), fun x hx => h.node x ((hn x).2 hx),
      fun x hx => h.zero x ((hn x).2 hx)⟩

lemma P1ktW.two {u : S22 → S2} {Rep : L → Form E2 sphTree2.X → Prop}
    (h : P1ktW d r δ sphTree2.X u Lv Rep) : P1ktW d r δ twoSpheres u Lv Rep :=
  fun v ζ h1 h2 => (h v ζ (p1kt_form_two.1 (p1kt_form_sph.1 (p1kt_form_two.2 h1))) h2).trans
    p1kt_form_sph.symm

end Lev

section Cast

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L} {d δ : ℝ} {r : ℕ}
  {Lv : L → Prop}

lemma P1ktW.eq {m : ℕ} {e : ℝ} {α β : StableMap omS2 m 3 e} (h : α = β)
    {P : P1Bz10At L g₀ J β.dom β.u} (H : P1ktW d r δ β.dom β.u Lv P.Rep) :
    P1ktW d r δ α.dom α.u Lv (p1bz13Eq h P).Rep := by subst h; exact H

lemma P1ktW.map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u' = u)
    {P : P1Bz10At L g₀ J X u} (H : P1ktW d r δ X u Lv P.Rep) :
    P1ktW d r δ X u' Lv (p1bz13Map h P).Rep := by subst h; exact H

lemma P1ktW.mapEq {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (P : P1htReal L g₀ J X u)
    (h : u = u') (H : P1ktW d r δ X u Lv P.Rep) : P1ktW d r δ X u' Lv (P.mapEq h).Rep := by
  subst h; exact H

lemma P1ktW.objEq {m n : ℕ} {e : ℝ} {α α' : StableMap omS2 m n e}
    (P : P1htReal L g₀ J α.dom α.u) (h : α = α') (H : P1ktW d r δ α.dom α.u Lv P.Rep) :
    P1ktW d r δ α'.dom α'.u Lv (P.objEq h).Rep := by subst h; exact H

lemma P1ktW.hzMap {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u = u')
    (P : P1htReal L g₀ J X u) (H : P1ktW d r δ X u Lv P.Rep) :
    P1ktW d r δ X u' Lv (p1hzMap e P).Rep := by subst e; exact H

lemma P1ktW.hzObj {n k : ℕ} {b : ℝ} {α β : StableMap omS2 n k b} (e : α = β)
    (P : P1htReal L g₀ J β.dom β.u) (H : P1ktW d r δ β.dom β.u Lv P.Rep) :
    P1ktW d r δ α.dom α.u Lv (p1hzObj e P).Rep := by subst e; exact H

end Cast

/-! ## 3. The relation given by the blocks -/

section Val

variable {K : ℕ} [Fact (3 ≤ K)] {k : ℕ} [P1ktKr K (2 + k)]
variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u₀ u : X.S → S2} {𝓛 𝓛i : X.S → E2 →L[ℝ] E2}
  {A : SectionAtlas (E := E2) X u₀} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma P1ktwBase.three (h : P1ktwBase K c u) : P1WiBase c u := by
  have h3 : 3 ≤ K := Fact.out
  refine ⟨h.cont, fun w z hz => p1wi_mono h3 (h.reg w z hz), fun w z hz ψ hψ hs h0 => ?_⟩
  exact ⟨(h.node w z hz ψ hψ hs h0).lim, (h.node w z hz ψ hψ hs h0).cls.mono h3⟩

variable (hB₀ : P1ktwBase K c u₀) (hB : P1ktwBase K c u) (hA : P1WiAtl A)
  (hL : ∀ y, (𝓛 y).comp (𝓛i y) = ContinuousLinearMap.id ℝ E2)
  (hL' : ∀ y, (𝓛i y).comp (𝓛 y) = ContinuousLinearMap.id ℝ E2)
  (hLJ : ∀ y, (𝓛 y).comp (jStd.J (u₀ y)) = (jStd.J (u y)).comp (𝓛 y))
  (hT : P1ktwTrs K c u₀ u 𝓛) (hT3 : P1WiTrs c u₀ u 𝓛)

include hC hJ hB₀ hB hA hL hL' hLJ hT hT3 in
/-- **The level of the blocks and the class of the form.**  Let `u` be of class `K ≥ 2 + k`, and `𝓛` the
transport `T_{u₀} → T_u` of class `K`.  Let the tuple of blocks `w` represent `𝓛⁻¹ ζ`, `ζ` of class
`(2, δ₀)` along `u`.  Then `w` is on level `k` if and only if `ζ` is of class `(2 + k, δ_k)`. -/
theorem p1kt_val_level (w : (fibreBlocks A δ h0 hmono) 0) {ζ : Form E2 X}
    (hζ : P1WiClass X u (δ 0) ζ) (hr : IsFormRep (fun y => (𝓛i y).comp (ζ y)) w) :
    w ∈ range ((fibreBlocks A δ h0 hmono).toBase k) ↔ P1ktForm (2 + k) X u (δ k) ζ := by
  have hδ : 0 ≤ δ k := Neck.δ_nonneg δ h0 hmono k
  have h1 := p1wi_val_back hC hJ hB₀.three hB.three hL hL' hLJ hT3 h0 hζ
  have h2 := (p1wi_class_iff hC hJ hB₀.three h0).1 h1
  refine (p1kt_flvl_iff k hr).trans ((p1kt_fb_iff hC hJ hB₀ hA hδ h2.1).trans ?_)
  have h3 : P1ktwOn (2 + k) c u₀ (δ k) (fun y => (𝓛i y).comp (ζ y)) ↔
      P1ktForm (2 + k) X u₀ (δ k) fun y => (𝓛i y).comp (ζ y) :=
    ⟨fun h => (p1ktw_class_iff hC hJ hB₀ hδ).2 ⟨h, h2.2⟩,
      fun h => ((p1ktw_class_iff hC hJ hB₀ hδ).1 h).1⟩
  refine h3.trans ⟨fun h => ?_, fun h => p1ktw_val_back hC hJ hB₀ hB hL hL' hLJ hT hδ h⟩
  have h4 := p1ktw_val_forth hC hJ hB₀ hB hLJ hT hδ h
  have e : (fun y => (𝓛 y).comp ((𝓛i y).comp (ζ y))) = ζ := funext fun y => by
    rw [← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp]
  rwa [e] at h4

end Val

section Act

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {κ : X.S → p1Conf3} {u : X.S → S2} (hκ : P1htAdm c κ)

include hC hJ hκ in
/-- **The change of a realisation by a twist.** -/
theorem p1kt_act_level (hu : P1ktwBase K c u) {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ) {L : Type*}
    {Lv : L → Prop} {Rep : L → Form E2 X → Prop} (H : P1ktW d r δ X u Lv Rep) :
    P1ktW d r δ X (fun y => p1Mob (κ y) (u y)) Lv fun v ζ =>
      Rep v fun y => (p1htDi κ u y).comp (ζ y) := by
  intro v ζ h1 h2
  have hv := p1kt_base_act hC hκ hu
  have hT := p1kt_trs_act hC hκ hu
  have e1 : ∀ y, ((p1MobAut (κ y)).d (u y)).comp (p1htDi κ u y) = ContinuousLinearMap.id ℝ E2 :=
    fun y => ContinuousLinearMap.ext fun v => p1ht_d_Di κ u y v
  have e2 : ∀ y, (p1htDi κ u y).comp ((p1MobAut (κ y)).d (u y)) = ContinuousLinearMap.id ℝ E2 :=
    fun y => ContinuousLinearMap.ext fun v => p1htDi_d κ u y v
  have e3 : ∀ y, ((p1MobAut (κ y)).d (u y)).comp (jStd.J (u y)) =
      (jStd.J (p1Mob (κ y) (u y))).comp ((p1MobAut (κ y)).d (u y)) := fun y =>
    p1bz10_d_J (p1MobAut (κ y)) (u y)
  have h3 := p1wi_val_back (u₀ := u) (𝓛 := fun y => (p1MobAut (κ y)).d (u y))
    (𝓛i := p1htDi κ u) hC hJ hu.three (p1ht_base_act hC hκ hu.three) e1 e2 e3
    (p1ht_trs_act hC hκ hu.three) hd h1
  refine (H v _ h3 h2).trans ⟨fun h => ?_, fun h => ?_⟩
  · have h4 := p1ktw_val_forth (𝓛 := fun y => (p1MobAut (κ y)).d (u y)) hC hJ hu hv e3 hT hδ h
    have e : (fun y => ((p1MobAut (κ y)).d (u y)).comp ((p1htDi κ u y).comp (ζ y))) = ζ :=
      funext fun y => ContinuousLinearMap.ext fun v => p1ht_d_Di κ u y (ζ y v)
    rwa [e] at h4
  · exact p1ktw_val_back (u₀ := u) (𝓛 := fun y => (p1MobAut (κ y)).d (u y)) (𝓛i := p1htDi κ u)
      hC hJ hu hv e1 e2 e3 hT hδ h

end Act

/-! ## 4. The double filtration -/

section DL

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

/-- `y ∈ Y_{m,k}`, `k ≤ m`: the base point is on level `m` and `y` on level `k` of `Y[0]`. -/
theorem p1kt_dl_le {m k : ℕ} (hk : k ≤ m) (y : Y) :
    y ∈ B.doubleLevel m k ↔ P y ∈ PX.levelSet m ∧ y ∈ B.toMPolyfold0.levelSet k := by
  obtain ⟨c, hc, hy⟩ := B.atlas.cover y
  have hx : P y ∈ c.φ.source := by rw [c.source_eq] at hy; exact hy
  rw [B.mem_levelSet0_iff_mem_doubleLevel, B.mem_doubleLevel_iff hc hy (Nat.le_succ_of_le hk),
    B.mem_doubleLevel_iff hc hy (Nat.le_succ k), PX.mem_levelSet_iff c.isChart hx, c.covers _ hy]
  exact ⟨fun h => ⟨h.1, range_toBase_mono _ hk h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- `y ∈ Y_{m,m+1}`: `y` is a point of level `m` of `Y[1]`. -/
theorem p1kt_dl_succ {m : ℕ} (y : Y) :
    y ∈ B.doubleLevel m (m + 1) ↔ ∃ u : B.One, B.oneVal u = y ∧ u ∈ B.toMPolyfold1.levelSet m := by
  constructor
  · intro hy
    have hy1 : y ∈ B.oneSet := fun c hc hyc =>
      range_toBase_mono c.F (Nat.le_add_left 1 m) (hy c hc hyc).2
    exact ⟨B.oneMk y hy1, rfl, (B.mem_levelSet1_iff_mem_doubleLevel (B.oneMk y hy1) m).2 hy⟩
  · rintro ⟨u, rfl, hu⟩
    exact (B.mem_levelSet1_iff_mem_doubleLevel u m).1 hu

/-- **A local strong bundle isomorphism preserves the double filtration** `Y_{m,k}`, `k ≤ m + 1`. -/
theorem p1kt_iso_dl {f : X → X'} {Φ : Y → Y'} {U : Set X} {U' : Set X'} (h : MBLocIso B B' f Φ U U')
    {m k : ℕ} (hk : k ≤ m + 1) {y : Y} (hy : P y ∈ U) :
    y ∈ B.doubleLevel m k ↔ Φ y ∈ B'.doubleLevel m k := by
  rcases Nat.lt_or_ge k (m + 1) with hkm | hkm
  · have hkm' : k ≤ m := Nat.lt_succ_iff.1 hkm
    obtain ⟨g, hg⟩ := h.base
    obtain ⟨Ψ, hΨ⟩ := h.zero
    rw [p1kt_dl_le hkm', p1kt_dl_le hkm', h.covers y hy, hg.mem_levelSet_iff hy m,
      hΨ.mem_levelSet_iff (show y ∈ P ⁻¹' U from hy) k]
  · obtain rfl : k = m + 1 := le_antisymm hk hkm
    obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := h.one
    rw [p1kt_dl_succ, p1kt_dl_succ]
    constructor
    · rintro ⟨v, rfl, hv⟩
      exact ⟨Φ₁ v, hΦ₁ v hy, (hd.mem_levelSet_iff (show v ∈ (P ∘ B.oneVal) ⁻¹' U from hy) m).2 hv⟩
    · rintro ⟨w, hw, hv⟩
      have hw' : w ∈ (P' ∘ B'.oneVal) ⁻¹' U' := by
        change P' (B'.oneVal w) ∈ U'
        rw [hw]; exact h.mapsTo_zero hy
      have h1 : P (B.oneVal (Ψ₁ w)) ∈ U := hd.mapsTo_inv hw'
      have h2 : Φ (B.oneVal (Ψ₁ w)) = Φ y := by rw [← hΦ₁ _ h1, hd.right_inv w hw', hw]
      obtain ⟨Ψ, hΨ⟩ := h.zero
      have h3 : B.oneVal (Ψ₁ w) = y := by
        rw [← hΨ.left_inv _ (show B.oneVal (Ψ₁ w) ∈ P ⁻¹' U from h1), h2,
          hΨ.left_inv y (show y ∈ P ⁻¹' U from hy)]
      refine ⟨Ψ₁ w, h3, (hd.mem_levelSet_iff (show Ψ₁ w ∈ (P ∘ B.oneVal) ⁻¹' U from h1) m).1 ?_⟩
      rw [hd.right_inv w hw']; exact hv

end DL

end GWMemoir
