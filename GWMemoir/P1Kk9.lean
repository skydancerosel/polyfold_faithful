import GWMemoir.P1Kk8

/-!
# The bundles over two charts at a triple point with the same twist and two tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, §3.6
(Proposition 3.39) and Theorem 1.8.  The conditions of `GWMemoir.P1Kk7` for the charts with the
three marked points on the ghost sphere, over two tree charts `C`, `C'`: the twist, the coordinate
`l` of the first marked point and the centre `κ₀` of the moduli are the same, the radii are
arbitrary.  The points `(λ, a, x)` and `(λ, a, S x)` have the same object, and the forms are
represented by `w` and by `R w`.

* `p1kk9_eqT`: the objects are equal;
* `p1kk9_datT`: the conditions of the comparison;
* **`p1kk9_locT`**: the bundles are locally comparable at the points over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

section T

variable {C C₀ : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀
set_option hygiene false in
local notation "ηA" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "ηB" => p1NEta (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')
set_option hygiene false in
local notation "PV" => ℂ × (Fin sphTree2.k → ℂ)
set_option hygiene false in
local notation "OA" => p1hgO C isCutoff_stdCutoff D
set_option hygiene false in
local notation "OB" => p1hgO C' isCutoff_stdCutoff D'

/-- The change of atlas on the readings of the forms. -/
theorem p1kk9_relT {R : ScOperator (ntFib C) (ntFib C')}
    (hR : ∀ (ξ : Form E2 sphTree2.X) (w : (ntFib C) 0), IsAntiOff jStd sphTree2.X ntCentre2.fold ξ →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 →
      IsFormRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ (R 0 w).1)
    {T : P1hdTw twoSpheres} {m : Fin 3 → S22} {Q : Fin 3 → S2} {a : ℂ} {η : Section E2 twoSpheres}
    {w : (ntFib C) 0} {d : ℝ} {α β : StableMap omS2 3 3 d} (hαβ : α = β)
    (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α) {ζ : Form E2 α.dom} {ζ' : Form E2 β.dom}
    (hz : HEq ζ ζ') (H : P1kbOut C T m Q a η w α ζ) : P1kbInt C' T m Q a η (R 0 w) β ζ' where
  zero h0 := by
    obtain ⟨hz', F, F1, F2, F3⟩ := H.zero h0
    exact ⟨hz', F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩
  ne h0 := by
    obtain ⟨hz', F, F1, F2, F3⟩ := H.ne h0
    exact ⟨hz', F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩

variable (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1) {D D' : P1hgDat}
  {hle : P1NBLe C} {hE : P1TripObjE0 C} {hle' : P1NBLe C'} {hE' : P1TripObjE0 C'}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D')
  (hA : D'.A = D.A) (hl : D'.l = D.l) (hκ : D'.κ₀ = D.κ₀)

include hA hl hκ in
/-- **The points with the same parameters and the same section have the same object.** -/
theorem p1kk9_eqT (x : OA) (x' : OB) (ha : x'.1.1 = x.1.1)
    (hη : ηB (p1nbIncl C' hle' x'.1.2) = ηA (p1nbIncl C hle x.1.2)) :
    p1hgObj h (p1hgParC hle hE x) = p1hgObj h' (p1hgParC hle' hE' x') := by
  have ka : (p1hgParC hle' hE' x').x.1.1 = (p1hgParC hle hE x).x.1.1 :=
    congrFun (congrArg Prod.snd ha) p1nbJ
  have kk : (p1hgParC hle' hE' x').κ = (p1hgParC hle hE x).κ := by
    change D'.κ₀ + x'.1.1.1 = D.κ₀ + x.1.1.1
    rw [ha, hκ]
  have kη : ηB (p1hgParC hle' hE' x').x.1.2 = ηA (p1hgParC hle hE x).x.1.2 := hη
  by_cases h0 : (p1hgParC hle hE x).x.1.1 = 0
  · obtain ⟨d, u⟩ := p1hgObj_zero_dom_u h (p1hgParC hle hE x) h0
    obtain ⟨d', u'⟩ := p1hgObj_zero_dom_u h' (p1hgParC hle' hE' x') (ka.trans h0)
    have key : ∀ (l l' κ κ' : ℂ) (_ : l' = l) (_ : κ' = κ) h1 h2,
        p1TripDom0F l κ h1 = p1TripDom0F l' κ' h2 := by
      rintro l _ κ _ rfl rfl _ _; rfl
    refine p1kk7_map_ext (d.trans ((key _ _ _ _ hl kk _ _).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [kη, hA]
  · obtain ⟨d, u⟩ := p1hgObj_ne_dom_u h (p1hgParC hle hE x) h0
    obtain ⟨d', u'⟩ := p1hgObj_ne_dom_u h' (p1hgParC hle' hE' x') (ka ▸ h0)
    have key : ∀ (a a' l l' κ κ' : ℂ) (_ : a' = a) (_ : l' = l) (_ : κ' = κ) h1 h2 h3 h1' h2' h3',
        p1TripDomSaF a l κ h1 h2 h3 = p1TripDomSaF a' l' κ' h1' h2' h3' := by
      rintro a _ l _ κ _ rfl rfl rfl _ _ _ _ _ _; rfl
    refine p1kk7_map_ext (d.trans ((key _ _ _ _ _ _ ka hl kk _ _ _ _ _ _).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [kη, hA, ka]

/-- The set of the points `(λ, a, x)` such that `(λ, a, S x)` satisfies the bounds of the second
chart. -/
def p1kk9GT (D' : P1hgDat) (S : ScOperator (ntEuSc C) (ntEuSc C')) :
    Set ((parDom PV (ntEuSc C)) 0) :=
  {y | ‖y.1‖ < 1} ∩ ({y | ‖y.1.1‖ < D'.t} ∩ ({y | ‖y.1.2‖ < ntSpA1 C'} ∩
    ({y | ‖y.1.2‖ < saA1 (p1nb_glueCharts C')} ∩ ({y | ‖y.1.2‖ < D'.s} ∩
      {y | ‖S 0 y.2‖ < D'.r}))))

lemma p1kk9GT_isOpen (S : ScOperator (ntEuSc C) (ntEuSc C')) : IsOpen (p1kk9GT D' S) := by
  have c0 : Continuous fun y : (parDom PV (ntEuSc C)) 0 => ‖y.1‖ := continuous_fst.norm
  have c1 : Continuous fun y : (parDom PV (ntEuSc C)) 0 => ‖y.1.1‖ :=
    (continuous_fst.comp continuous_fst).norm
  have c2 : Continuous fun y : (parDom PV (ntEuSc C)) 0 => ‖y.1.2‖ :=
    (continuous_snd.comp continuous_fst).norm
  exact (isOpen_lt c0 continuous_const).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt c2 continuous_const).inter ((isOpen_lt c2 continuous_const).inter
      ((isOpen_lt c2 continuous_const).inter
        (isOpen_lt ((S 0).continuous.comp continuous_snd).norm continuous_const)))))

/-- A point `(λ, a, x)` with `λ` in the disc, `a = 0` and `‖S x‖` small is in this set. -/
lemma p1kk9GT_mem {S : ScOperator (ntEuSc C) (ntEuSc C')} {y : (parDom PV (ntEuSc C)) 0}
    (ht : ‖y.1.1‖ < D'.t) (ht1 : D'.t ≤ 1) (ha : y.1.2 = 0) (hS : ‖S 0 y.2‖ < D'.r) :
    y ∈ p1kk9GT D' S := by
  refine ⟨?_, ht, ?_, ?_, ?_, hS⟩
  · change ‖y.1‖ < 1
    rw [Prod.norm_def, ha, norm_zero]
    exact max_lt (ht.trans_le ht1) one_pos
  · change ‖y.1.2‖ < _
    rw [ha, norm_zero]; exact ntSpA1_pos _
  · change ‖y.1.2‖ < _
    rw [ha, norm_zero]; exact saA1_pos _
  · change ‖y.1.2‖ < _
    rw [ha, norm_zero]; exact D'.spos

variable (F : P1hyFit C D) (F' : P1hyFit C' D')

lemma p1kk9_keta (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (x : (ntEuSc C) 0) :
    ntKEta C x = p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle x) :=
  (p1bw_kEta C hle x).symm

include h1 h1' hA hl hκ in
/-- **The conditions of the comparison at a triple point.** -/
theorem p1kk9_datT {S : ScOperator (ntEuSc C) (ntEuSc C')}
    (hS : ∀ x, ηB (p1nbIncl C' hle' (S 0 x)) = ηA (p1nbIncl C hle x))
    {R : ScOperator (ntFib C) (ntFib C')}
    (hR : ∀ (ξ : Form E2 sphTree2.X) (w : (ntFib C) 0), IsAntiOff jStd sphTree2.X ntCentre2.fold ξ →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 →
      IsFormRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ (R 0 w).1) :
    P1kk7Dat (Φ := p1bcTFam C) (Φ' := p1bcTFam C')
      (fun y : ULift.{1} OA => p1hyOb hle hE h y.down)
      (fun y v ζ => (p1hyAt F hle hE h y.down).Rep v ζ)
      (fun y : ULift.{1} OB => p1hyOb (C := C') hle' hE' h' y.down)
      (fun y v ζ => (p1hyAt (C := C') F' hle' hE' h' y.down).Rep v ζ) (p1kk9GT D' S) S R := by
  have hSk : ∀ x, ntKEta C' (S 0 x) = ntKEta C x := fun x =>
    (p1kk9_keta C' hle' _).trans ((hS x).trans (p1kk9_keta C hle x).symm)
  have key : ∀ (y : ULift.{1} OA) (y' : ULift.{1} OB), y'.down.1 = p1kkPar S y.down.1 →
      p1hyOb hle hE h y.down = p1hyOb (C := C') hle' hE' h' y'.down := fun y y' e =>
    p1kk9_eqT h h' hA hl hκ y.down y'.down (congrArg Prod.fst e)
      ((congrArg (fun z => ηB (p1nbIncl C' hle' z)) (congrArg Prod.snd e)).trans (hS y.down.1.2))
  refine ⟨p1kk9GT_isOpen S, fun y hy => hy.1, fun y hy hyO => ?_, fun y y' _ e => key y y' e,
    fun y y' hy e v t ζ ζ' ht hz hv => ?_⟩
  · obtain ⟨-, ⟨m1, m2, m3⟩, -, -⟩ := (p1hl_hg_mem (hβ := isCutoff_stdCutoff)).1 hyO
    obtain ⟨-, k1, k2, k3, k4, k5⟩ := hy
    refine (p1hl_hg_mem (hβ := isCutoff_stdCutoff)).2 ⟨?_, ⟨k2, ?_, k5⟩, k3, k4⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact k1
    · refine p1kk7_proj h1 h1' isCutoff_stdCutoff m1 k2 (η := ntKEta C y.2)
        (ntKEta_spec C y.2).2.2.1 ?_ m2
      have k := (ntKEta_spec C' (S 0 y.2)).2.2.1
      rw [hSk] at k
      exact k
  · obtain ⟨m1, m2⟩ := p1kb5_out F hle hE h y.down v ζ hv
    have ha : y'.down.1.1 = y.down.1.1 := congrArg Prod.fst e
    have hη : ntKEta C' y'.down.1.2 = ntKEta C y.down.1.2 :=
      (congrArg (ntKEta C') (congrArg Prod.snd e)).trans (hSk y.down.1.2)
    refine p1kb5_in F' hle' hE' h' y'.down (R 0 v.1.down) t ζ' ?_
      ⟨p1kk8_anti (key y y' e) hz m1, ?_⟩
    · have k : ∀ (p : PV) (z : (ntFib C') 0), y'.down.1.1 = p → (p1bcTFam C').P p 0 z =
          p1b3Rho C' (fun _ => y'.down.1.1.2 p1nbJ) 0 z := by
        rintro _ z rfl
        rw [p1hy_P (p1hy_mem_O y'.down.2).1.le, p1kb7_const]
        rfl
      exact ht.trans (k _ _ ha)
    · have hk : p1kbK D' y'.down.1 = p1kbK D y.down.1 := by
        change D'.κ₀ + y'.down.1.1.1 = D.κ₀ + y.down.1.1.1
        rw [ha, hκ]
      rw [hη, hk, ha, hA, hl]
      exact p1kk9_relT hR (key y y' e) (p1hg_aut h _) hz m2

variable (h2 : ∀ j, (ntA2 C).s0 j = 1) (h2' : ∀ j, (ntA2 C').s0 j = 1)
  {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs' : p1hgOb C' hle' hE' isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)

include hA hl hκ in
/-- **The bundles over two charts at a triple point with the same twist** and two tree charts are
locally comparable at the points over `a = 0` with the same modulus and the same section. -/
theorem p1kk9_locT (hEc : P1TripEc C) (hEc' : P1TripEc C') {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
    (q : (p1hyBd F hle hE h2 h haut hs).toB.O) (q' : (p1hyBd F' hle' hE' h2' h' haut' hs').toB.O)
    (ha : (ULift.down q : OA).1.1.2 = 0) (ha' : (ULift.down q' : OB).1.1 = (ULift.down q : OA).1.1)
    (hη : ntKEta C' (ULift.down q' : OB).1.2 = ntKEta C (ULift.down q : OA).1.2) :
    P1zbLocAt (p1hyBd F hle hE h2 h haut hs).toB (p1hyBd F' hle' hE' h2' h' haut' hs').toB
      q q' := by
  have g1 := p1kbT_good hle hE h2 F h haut hs
  have g2 := p1kbT_good hle' hE' h2' F' h' haut' hs'
  obtain ⟨S, hS⟩ := p1kk_exists_T (C := C) (C₀ := C₀) hle hE h2 hle' hEc' h2' hW
  obtain ⟨S', hS'⟩ := p1kk_exists_T (C := C') (C₀ := C) hle' hE' h2' hle hEc h2 hW
  obtain ⟨⟨R, hR⟩, R', hR'⟩ := p1kk8_exists_R (C := C) (C₀ := C₀) h2 h2' rfl rfl
  have d := p1kk9_datT (hE := hE) (hE' := hE') h2 h2' h h' hA hl hκ F F' hS hR
  have d' := p1kk9_datT (C := C') (C₀ := C) (hE := hE') (hE' := hE) h2' h2 h' h hA.symm hl.symm
    hκ.symm F' F hS' hR'
  have e : (ULift.down q' : OB).1 = p1kkPar S (ULift.down q : OA).1 := by
    refine Prod.ext ha' ?_
    have k := (p1kk9_keta C' hle' (ULift.down q' : OB).1.2).symm.trans
      (hη.trans ((p1kk9_keta C hle _).trans (hS (ULift.down q : OA).1.2).symm))
    have k' := congrArg Subtype.val (p1kk_eta_inj _ _ _ _ _ k)
    rw [p1nbIncl_val, p1nbIncl_val] at k'
    exact Subtype.ext k'
  have e' : (ULift.down q : OA).1 = p1kkPar S' (ULift.down q' : OB).1 := by
    refine Prod.ext ha'.symm ?_
    have k := (p1kk9_keta C hle (ULift.down q : OA).1.2).symm.trans
      (hη.symm.trans ((p1kk9_keta C' hle' _).trans (hS' (ULift.down q' : OB).1.2).symm))
    have k' := congrArg Subtype.val (p1kk_eta_inj _ _ _ _ _ k)
    rw [p1nbIncl_val, p1nbIncl_val] at k'
    exact Subtype.ext k'
  have t1 : ‖(ULift.down q : OA).1.1.1‖ < D.t := by
    have k := (p1hgParC hle hE (ULift.down q : OA)).mem
    rwa [p1hgParC_κ, mem_ball, dist_eq_norm, add_sub_cancel_left] at k
  have t2 : ‖(ULift.down q' : OB).1.1.1‖ < D'.t := by
    have k := (p1hgParC hle' hE' (ULift.down q' : OB)).mem
    rwa [p1hgParC_κ, mem_ball, dist_eq_norm, add_sub_cancel_left] at k
  refine p1kk7_locAt g1 g2 (fun y => p1hg_aut h _) (fun y => p1hg_aut h' _)
    (fun y y' hy => ULift.ext _ _ ((p1hg_iso_iff C hle hE h2 _ h _ _).1 hy))
    (fun y y' hy => ULift.ext _ _ ((p1hg_iso_iff C' hle' hE' h2' _ h' _ _).1 hy)) d d' ?_ ?_ e
  · refine p1kk9GT_mem ?_ F'.ht ha ?_
    · exact (congrArg (fun z => ‖z.1‖) ha').symm.trans_lt t2
    · exact (congrArg (fun z => ‖z.2‖) e).symm.trans_lt (p1hy_mem_O (ULift.down q' : OB).2).2.2
  · refine p1kk9GT_mem ?_ F.ht ((congrArg Prod.snd ha').trans ha) ?_
    · exact (congrArg (fun z => ‖z.1‖) ha').trans_lt t1
    · exact (congrArg (fun z => ‖z.2‖) e').symm.trans_lt (p1hy_mem_O (ULift.down q : OA).2).2.2

end T

end GWMemoir
