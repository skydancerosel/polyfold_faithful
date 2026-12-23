import GWMemoir.P1Ht10
import GWMemoir.P1Hm9

/-!
# Bundle data with forms over the chart at a twisted nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.10, 1.11
(pp. 8–9), Propositions 3.39, 4.7, 4.23, 4.25 and Theorem 4.6, for the uniformizing family
`p1hfUnif` of `GWMemoir.P1Hf5`.

* `p1htU`: the family `p1hfUnif` on a category of stable maps which contains its objects;
* `p1htDat`: the strong bundle with fibres `P_a(F₀)` over it; `p1htG`: the section `g + s_A`;
* **`p1htBd`**: the bundle data with forms (`P1hmBd`);
* **`p1htBd_ok`**: all conditions `P1hmBd.Ok` with the index `6`;
* **`p1ht_exists_ok`**: they hold for a chart at every twisted centre of the class `[ℙ¹]`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The fibre `p⁻¹(x) ≃L P_{x₁}(X₀)` of `p1bgBundle`. -/
def p1htFibCLE {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : ScBanach} {O : Set ((parDom V W) 0)} (Φ : P1FibFam V) (x : ULift.{1} O) :
    (p1bgP (O := O) Φ ⁻¹' {x}) ≃L[ℝ] p1bgFib Φ x where
  toLinearEquiv := (p1bgFibEquiv Φ x).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
    continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)
local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "HR" => p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "O0" => p1hfO0 hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)

/-! ## 1. The bundle data -/

/-- **The uniformizing family on a category which contains its objects.** -/
abbrev p1htU : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU hsub (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO h1)

local notation "UU" => p1htU (haut := haut) hO h1 hsub

theorem p1htU_obj (z : ULift.{1} OO) : ((UU).obj z).1 = p1hfObj hO z.down := rfl

/-- The fibres `L(x) = P_{x₁}(F₀)`, with the trivial action. -/
def p1htRep : GwIsoBunRep (UU) (ULift.{1} ((ΦN).X 0)) where
  L q := p1fLU (ΦN) q.down.1.1
  isClosed_L _ := (p1f_isClosed_L (ΦN) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action on the total space. -/
@[instance_reducible] def p1htAct : MulAction (UU).G (P1bgY (O := OO) (ΦN)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The bundle data**: the strong bundle `p1bgBundle` with fibre `P_a(F₀)` over `(a, η)`. -/
def p1htDat : GwIsoBunData (UU) (ULift.{1} ((ΦN).X 0)) where
  rep := p1htRep F hO h1 hsub
  K := P1bgY (O := OO) (ΦN)
  p := p1bgP (O := OO) (ΦN)
  addK q := p1bgFibAddCommGroup (O := OO) (ΦN) q
  modK q := p1bgFibModule (O := OO) (ΦN) q
  B := p1bgBundle HR O0 (p1htDB hG hσ hδ0 F)
  actK := p1htAct F hO h1 hsub
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ := StrongBundle.IsStrongBundleMap.id
    (p1bgBundle HR O0 (p1htDB hG hσ hδ0 F))
  fiber q := (p1htFibCLE (ΦN) (show ULift.{1} OO from q)).trans (p1fUpCLE (ΦN) _)
  fiber_smul _ _ := rfl

local notation "DD" => p1htDat (haut := haut) F hO h1 hsub

/-- **The section `g + s_A` as values in the fibres.** -/
def p1htG' (x : (UU).O) : (DD).rep.L x := p1htg F hO (ULift.down x)

/-- The vector of the fibre at a point of the total space. -/
def p1htVec (k : (DD).K) : P1htL F (ULift.down ((DD).p k)) := (DD).fiber ((DD).p k) ⟨k, rfl⟩

/-- **`k` represents the form `ξ`** along the map of the object under it. -/
def p1htR (k : (DD).K) (ξ : Form E2 ((UU).obj ((DD).p k)).1.dom) : Prop :=
  (p1htAt F hO (ULift.down ((DD).p k))).Rep (p1htVec F hO h1 hsub k) ξ

/-- **The bundle data with forms over the chart.** -/
def p1htBd : P1hmBd (UU) where
  F := ULift.{1} ((ΦN).X 0)
  D := DD
  Rep := p1htR F hO h1 hsub
  g := p1htG' F hO h1 hsub

/-! ## 2. The conditions -/

/-- The section through the fibres. -/
theorem p1ht_sec_eq : (p1htBd (haut := haut) F hO h1 hsub).sec =
    p1bgSec (O := OO) (Φ := ΦN) (p1htSec_fix F hO) := by
  funext z
  refine (DD).ext ((DD).p_lift z _) ?_
  exact ((DD).ι_lift z (p1htG' F hO h1 hsub z)).trans rfl

theorem p1ht_h47 : Prop_4_7_section (p1htBd (haut := haut) F hO h1 hsub).D.B
    (p1htBd (haut := haut) F hO h1 hsub).sec := by
  rw [p1ht_sec_eq]
  exact p1ho_sec_prop_4_7 HR O0 (p1htDB hG hσ hδ0 F) (p1htG₀_fix F) (p1htTw_fix F hO)
    (p1htG₀_prop_4_7 F) (p1htTw_plus F)

theorem p1ht_hch : ∀ x ∈ (UU).P.smoothSet, ChartProps
    (B := (p1htBd (haut := haut) F hO h1 hsub).D.B) (p1htBd (haut := haut) F hO h1 hsub).sec x := by
  intro x hx
  rw [p1ht_sec_eq]
  exact p1ho_chartProps HR O0 (p1htDB hG hσ hδ0 F) (p1htG₀_fix F) (p1htTw_fix F hO)
    (p1htG₀_prop_4_7 F).1 (p1htTw_plus F) (p1htG₀_point F) x hx

theorem p1ht_hfi : ∀ x ∈ (UU).P.smoothSet, Index46FFillerIndex
    (p1htBd (haut := haut) F hO h1 hsub).D.B (p1htBd (haut := haut) F hO h1 hsub).sec x 6 := by
  intro x hx
  rw [p1ht_sec_eq]
  exact p1ho_fillerIndex HR O0 (p1htDB hG hσ hδ0 F) (p1htG₀_fix F) (p1htTw_fix F hO)
    (p1htG₀_prop_4_7 F).1 (p1htTw_plus F) (p1htG₀_point F) (p1htG₀_idx F) x hx

/-- **The section is sc-Fredholm with tame germs.** -/
theorem p1ht_fredholm : (p1htBd (haut := haut) F hO h1 hsub).D.B.IsScFredholmSection
      (p1htBd (haut := haut) F hO h1 hsub).sec ∧
    (p1htBd (haut := haut) F hO h1 hsub).D.B.IsScFredholmSectionTame
      (p1htBd (haut := haut) F hO h1 hsub).sec := by
  rw [p1ht_sec_eq]
  exact p1ho_tame HR O0 (p1htDB hG hσ hδ0 F) (p1htG₀_fix F) (p1htTw_fix F hO)
    (p1htG₀_prop_4_7 F) (p1htTw_plus F) (p1htG₀_point F)

/-- **The vectors are exactly the forms of the class.** -/
theorem p1ht_good : (p1htBd (haut := haut) F hO h1 hsub).toB.Good where
  ex k := (p1htAt F hO _).ex _
  uniq k k' hk f ξ hξ hξ' := by
    refine (DD).ext hk ?_
    have key : ∀ (q q' : (UU).O) (_ : q = q') (v : P1htL F (ULift.down q))
        (v' : P1htL F (ULift.down q')) (f : (p1hfObj hO (ULift.down q)).Iso
          (p1hfObj hO (ULift.down q'))) (ξ : Form E2 (p1hfObj hO (ULift.down q)).dom),
        (p1htAt F hO _).Rep v ξ → (p1htAt F hO _).Rep v' (f.symm.φ.pullbackForm ξ) →
        (v : ULift.{1} ((ΦN).X 0)) = v' := by
      rintro q _ rfl v v' f ξ h2 h3
      obtain rfl := p1hf_aut hO _ f
      have e : (StableMap.Iso.refl (p1hfObj hO (ULift.down q))).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      rw [e] at h3
      exact congrArg Subtype.val ((p1htAt F hO _).uniq _ _ _ h2 h3)
    exact key _ _ hk _ _ f ξ hξ hξ'
  rigid x f := p1hf_aut hO _ f
  inj x y f := ULift.ext _ _ (p1hf_inj hO _ _ h1 f.some)

/-- **The section represents `∂̄_J`.** -/
theorem p1ht_rep (x : (UU).O) : (p1htBd (haut := haut) F hO h1 hsub).Rep
    ((p1htBd (haut := haut) F hO h1 hsub).sec x)
    (((UU).obj ((DD).p ((p1htBd (haut := haut) F hO h1 hsub).sec x))).1.dbar jStd) := by
  have key : ∀ (q : (UU).O) (v : P1htL F (ULift.down q)),
      (v : ULift.{1} ((ΦN).X 0)) = p1htG' (haut := haut) F hO h1 hsub q →
      (p1htAt F hO (ULift.down q)).Rep v ((p1hfObj hO (ULift.down q)).dbar jStd) := by
    intro q v hv
    obtain rfl : v = p1htg F hO (ULift.down q) := Subtype.ext hv
    exact (p1htAt F hO _).sec
  refine key _ _ ?_
  have h2 := (DD).ι_lift x (p1htG' F hO h1 hsub x)
  refine h2.trans ?_
  have h3 := (DD).p_lift x (p1htG' F hO h1 hsub x)
  exact congrArg (fun q => (p1htG' (haut := haut) F hO h1 hsub q : ULift.{1} ((ΦN).X 0))) h3.symm

/-- The values at the marked points of `M_{A}(ex(u₀, w))`. -/
def p1htEvG (T : P1hdTw twoSpheres) (s : Fin 3) (w : Fin 3 → E2) : Fin 3 → S2 := fun i =>
  p1Mob (T.c ((p1NDom0 s).marked i)) (p1nstEvG s p1Std w i)

lemma contMDiff_p1htEvG (T : P1hdTw twoSpheres) (s : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) (powModel E2 3) ∞ (p1htEvG T s) := by
  refine p1ev_contMDiff_pi fun i => ?_
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).contDiff.contMDiff
  exact (contMDiff_p1Mob_left _).comp ((contMDiff_p1Mob_left p1Std).comp
    ((p1cev_contMDiff_ex (p1NFold ((p1NDom0 s).marked i))).comp hp))

/-- **The evaluation at the marked points is sc-smooth on the chart.** -/
theorem p1ht_ev : (UU).P.IsScSmoothMap (powMPolyfold E2 S2 3)
    fun x => ULift.up (evObj (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) ((UU).obj x)) := by
  have h := p1cev_retract_comp HR O0 Homeomorph.ulift
    (p1nstEvLin hA δ h0 hmono hD D.lab) (G := fun w => ULift.up (p1htEvG D.A D.lab w))
    (contMDiff_p1htEvG D.A D.lab)
  refine h.congr fun z _ => congrArg ULift.up (funext fun i => ?_)
  exact ((p1hfObj_ev hO (ULift.down z) i).trans (p1hfEv_eq _ i)).symm

/-- **All conditions on the bundle data hold, with the index `6`.** -/
theorem p1htBd_ok : (p1htBd (haut := haut) F hO h1 hsub).Ok 6 where
  good := p1ht_good F hO h1 hsub
  rep := p1ht_rep F hO h1 hsub
  h47 := p1ht_h47 F hO h1 hsub
  hch := p1ht_hch F hO h1 hsub
  hfi := p1ht_hfi F hO h1 hsub
  hz0 x h := p1ht_hz0 F hO (ULift.down x) h
  hz1 x h hc := p1ht_hz1 F hO (ULift.down x) h hc
  chart := p1_chartGood_parRetract (V := ℂ) HR (quadDominated_p1NEuSc hA δ h0 hmono hD) O0
  ev := p1ht_ev hO h1 hsub

end Chart

/-! ## 3. Witness -/

/-- **At every twisted centre with the areas of the class `[ℙ¹]` there is a chart with bundle data
which satisfies all conditions**, on the category of its own objects. -/
theorem p1ht_exists_ok (T : P1hdTw twoSpheres) (lab : Fin 3)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1) (D : P1hfDat)
      (f : (p1NDom0 lab).Iso (p1NDom0 lab)) (hO : P1hfOK hA nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D)
      (F : P1htFit (A := A) nodeWeights D.r)
      (haut : ∀ α ∈ ⋃ _ : Unit, p1hfOb hA _ _ _ _ hG hσ nodeWeights_spec.1 isCutoff_stdCutoff hO,
        ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α),
      D.lab = lab ∧ (∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y)) ∧
      (p1htBd (haut := haut) F hO h1 (subset_iUnion (fun _ : Unit =>
        p1hfOb hA _ _ _ _ hG hσ nodeWeights_spec.1 isCutoff_stdCutoff hO) ())).Ok 6 := by
  obtain ⟨A, hA, hG, hσ, h1, D, f, hl, hO, hV, ⟨F⟩⟩ := p1ht_exists_all T lab hm hg
  refine ⟨A, hA, hG, hσ, h1, D, f, hO, F, fun α hα => ?_, hl, hV, p1htBd_ok F hO h1 _⟩
  obtain ⟨_, hα⟩ := mem_iUnion.1 hα
  exact p1hf_haut _ _ _ _ _ _ _ _ _ hO α hα

end GWMemoir
