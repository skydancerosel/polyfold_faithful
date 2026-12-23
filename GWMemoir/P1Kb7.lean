import GWMemoir.P1Kb6

/-!
# The fibre maps between two charts at twisted triple points, at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17,
Proposition 3.39 (p. 114) and Theorem 1.10 (p. 8): near a point over `a = 0` the vectors of the
fibres of two charts at twisted triple points correspond by the pull-back of `(0,1)`-forms along
the isomorphisms of the objects, and this is an sc-smooth map of the fibres on `[0]` and `[1]`.  The
modulus `κ` moves only the third marked point.

* `p1kb7_out_int`: the pull-back of a represented form is represented, in the normal forms;
* `p1kb7_lift`: the lift near a nodal point with its coefficients;
* **`p1kb7_forms`**: the fibre maps `T(q)` near a nodal point and the pull-back of forms;
* **`p1kb7_half`**, **`p1kbT_TT_zero`**: the bundles over two charts are locally comparable at the
  nodal points;
* **`p1kb_TT`**: at every pair of isomorphic objects.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The normal forms -/

section Norm

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono)

/-- **The pull-back of a represented form is represented**, for objects with the normal forms
`(T, m, Q, a, x)` and `(T', m', Q', a', x')` related by the domain maps `M_e`, `M_f`. -/
theorem p1kb7_out_int {d : ℝ} {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g')
    {T T' : P1hdTw twoSpheres} {e f : p1Conf3} {a a' : ℂ}
    {x : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {x' : (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0}
    {u u' : (ntFib C) 0} (R : P1kbRel C hA hD hB hDB T T' e f a a' x x') (hz : a = 0 ↔ a' = 0)
    (hl : ‖a‖ < 1 / 2) (hl' : ‖a'‖ < 1 / 2) (hd : a ≠ 0 → P1kaDisc T T' e f a a')
    (he : a = 0 → p1Mob e (pt 2) = pt 2) (hf : a = 0 → p1Mob f (pt 2) = pt 2)
    {m m' : Fin 3 → S22} {Q Q' : Fin 3 → S2} (hm' : P1NMarkAdm m')
    (hQ' : a' ≠ 0 → Injective Q') (hmk : a = 0 → ∀ i, Sum.map (p1Mob e) (p1Mob f) (m' i) = m i)
    (hmk' : a ≠ 0 → ∀ i, p1Mob e (Q' i) = Q i)
    (H : P1hnGoal C (p1hnGP a' (p1hn10Gm T T' e) (p1hn10Gg T T' f))
      (p1hnGM a' (p1hn10Gm T T' e) (p1hn10Gg T T' f)) (p1bxMd e) (p1bxMd f) a a'
      (p1NEta hA C.δ C.h0 C.hmono hD x) (p1NEta hB C.δ C.h0 C.hmono hDB x') u u')
    {ζ : Form E2 α.dom} (hζ : P1kbOut C T m Q a (p1NEta hA C.δ C.h0 C.hmono hD x) u α ζ)
    (g : α.Iso α') :
    P1kbInt C T' m' Q' a' (p1NEta hB C.δ C.h0 C.hmono hDB x') u' α' (g.symm.φ.pullbackForm ζ) := by
  constructor
  · intro ha'
    have ha := hz.2 ha'
    obtain ⟨hm, F, F1, F2, F3⟩ := hζ.zero ha
    exact ⟨hm', p1hn10_goal_geo_zero huniq ha ha' hm hm' (he ha) (hf ha) (hmk ha)
      (R.zero_main ha) (R.zero_ghost ha) H F1 F2 F3 g⟩
  · intro ha'
    have ha : a ≠ 0 := fun h => ha' (hz.1 h)
    obtain ⟨hQ, F, F1, F2, F3⟩ := hζ.ne ha
    obtain ⟨ρ, ρ', r, d1, d2, d3, d4, d5, d6, d7⟩ := hd ha
    exact ⟨hQ' ha', p1hn10_goal_geo_ne huniq ha ha' hl hl' d1 d2 d3 d4 d5 d6 d7 (R.conj ha) hQ
      (hQ' ha') (hmk' ha) (R.ne ha) H F1 F2 F3 g⟩

end Norm

/-! ## 2. The lift with its coefficients -/

section Pair

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D D' : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')
  (hδ : ∀ m, C.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)

set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
set_option hygiene false in
local notation "OT" => p1hgO C isCutoff_stdCutoff D
set_option hygiene false in
local notation "OT'" => p1hgO C isCutoff_stdCutoff D'
set_option hygiene false in
local notation "LIFT" => P1huLift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C)
  (p1nb_sigDisc C) stdCutoff isCutoff_stdCutoff D.l D'.l D.A D'.A {x | ‖x‖ < D'.r}

include hEc h1 hδ hW in
/-- **The lift near a nodal point, with its coefficients.** -/
theorem p1kb7_lift
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (q : OT) (q' : OT') (hq : q.1.1.2 = 0)
    (hi : Nonempty ((p1hgObj h (p1hgParC hle hE q)).Iso (p1hgObj h' (p1hgParC hle hE q')))) :
    ∃ (v : EU2 0 → ℂ × ℂ) (V : Set (EN 0)) (F : EN 0 → EN 0) (M : ℝ) (Vw : Set (ℂ × ℂ))
      (N : Set (ℂ × ℂ × ℂ)), LIFT (p1ttJ C hle q.1).2 (p1ttJ C hle q'.1).2 v V F ∧
      P1ttCoef (v (p1ttJ C hle q.1).2) (p1ttB D.l D'.l) p1ttK1 p1ttK2 p1ttDp (p1ttDm D.l D'.l)
        (p1ttA D.l D'.l) M Vw N ∧
      p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle q.1) = ((0 : ℂ), v (p1ttJ C hle q.1).2) ∧
      (∀ s ∈ V, sdnl_cZ s.1 = Complex.exp (2 * Real.pi *
        (p1ttDm D.l D'.l (p1ttPar (p1ttA D.l D'.l) v s) -
          p1ttDp (p1ttPar (p1ttA D.l D'.l) v s))) * sdnl_cZ (p1ttPar (p1ttA D.l D'.l) v s).1) ∧
      q.1 ∈ p1hu4U hle D D' v V F ∧ p1hu4F hle D D' v F q.1 = q'.1 := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle hE q' with hp'
  have ha : p.x.1.1 = 0 := congrFun hq p1nbJ
  obtain ⟨f⟩ := id hi
  obtain ⟨ha', hk, e, hrel⟩ := p1hu3_rel_of_iso h h' p p' ha f
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  obtain ⟨v, V₀, F, L₀⟩ := p1hu2_lift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C)
    (p1nb_sigDisc C) h1 C.hδ0 hδ hW isCutoff_stdCutoff hl (p1hgOK_lam h' p').2.2.1 D.A D'.A hrel
    p'.zero (fun s hs => h'.nondeg (p1nb_glueCharts C) h1 (p1hg_norm_lt p') p'.zero hs)
    (N₁ := {x | ‖x‖ < D.r}) (N₂ := {x | ‖x‖ < D'.r})
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_norm continuous_const)
    (fun x hx => hN x hx) (fun x hx => (hN' x hx).imp fun _ k => k.1) (p1hg_norm_lt p)
    (p1hg_norm_lt p')
  obtain ⟨V, M, Vw, N, L, HC, hP₀, hcb⟩ := p1kb6_coef hl (p1hgOK_lam h' p').2.2.1 L₀
  have hJ : p1ttJ C hle q.1 = ((0 : ℂ), p.x.1.2) := Prod.ext ha rfl
  have hV : p1ttJ C hle q.1 ∈ V := by rw [hJ]; exact L.mem
  have hF : F (p1ttJ C hle q.1) = ((0 : ℂ), p'.x.1.2) := by rw [hJ, L.base]
  have hF1 : (F (p1ttJ C hle q.1)).1 = 0 := by rw [hF]
  have hkp : p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle q.1)) (D.κ₀ + q.1.1.1) =
      D'.κ₀ + q'.1.1.1 := by
    rw [p1ttKp, ← L.fst _ hV, hF1, sdnl_cZ_zero, mul_zero, zero_div, mul_zero, add_zero]
    exact hk
  have hqU : q.1 ∈ p1hu4U hle D D' v V F := by
    refine ⟨hV, ?_, ?_⟩
    · rw [p1ttFm_par, add_sub_cancel, hkp]
      exact p'.mem
    · rw [p1ttFm_par]
      change ‖(F (p1ttJ C hle q.1)).1‖ < _
      rw [hF1, norm_zero]
      exact lt_min D'.spos (ntSpA1_pos C)
  have ha2 : q'.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact ha'
  refine ⟨v, V, F, M, Vw, N, L, HC, by rw [hJ]; exact hP₀, hcb, hqU, ?_⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [p1ttFm_par, hkp, add_sub_cancel_left, hF1]
    exact Prod.ext rfl ha2.symm
  · rw [p1ttFm_val (p1hu4_mem_ntEu hEc L hV)]
    change (F (p1ttJ C hle q.1)).2.1 = _
    rw [hF]
    exact p1nbIncl_val C hle q'.1.2

variable {x₀ x₀' : EU2 0} {v : EU2 0 → ℂ × ℂ} {V : Set (EN 0)} {F : EN 0 → EN 0}
  (L : LIFT x₀ x₀' v V F)

include L in
/-- The relations of the maps of the objects along a lift. -/
lemma p1kb7_rel {s : EN 0} (hs : s ∈ V) :
    P1kbRel C (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_isStdNeck C) (p1nb_dense C) D.A D'.A
      (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v s))
      (p1ttCg p1ttK1 p1ttK2 (p1ttDm D.l D'.l) (p1ttPar (p1ttA D.l D'.l) v s)) s.1
      (p1ttPar (p1ttA D.l D'.l) v s).1 s.2 (F s).2 where
  zero_main ha := L.rel_zero_main s hs ha
  zero_ghost ha := L.rel_zero_ghost s hs ha
  ne ha := by rw [← L.fst s hs]; exact L.rel_ne s hs ha
  conj ha := by rw [← L.fst s hs]; exact L.conj s hs ha

include hEc L in
/-- **The point over the image of a lift** is the only one with an isomorphic object. -/
lemma p1kb7_image (y : OT) (y' : OT')
    (hy : y.1 ∈ p1hu4U hle D D' v V F)
    (hi : Nonempty ((p1hgObj h (p1hgParC hle hE y)).Iso (p1hgObj h' (p1hgParC hle hE y'))))
    (h1 : ∀ j, (ntA2 C).s0 j = 1) : y'.1 = p1hu4F hle D D' v F y.1 := by
  let z : OT' := ⟨p1hu4F hle D D' v F y.1, p1hu4_mem_O (hβ := isCutoff_stdCutoff) hEc L hy⟩
  obtain ⟨i1⟩ := p1hu4_iso_of_lift (hE := hE) (hβ := isCutoff_stdCutoff) hEc h h' L (q := y)
    (q' := z) hy rfl
  obtain ⟨i2⟩ := hi
  exact congrArg Subtype.val ((p1hg_iso_iff C hle hE h1 isCutoff_stdCutoff h' y' z).1
    ⟨i2.symm.trans i1⟩)

/-! ## 3. The fibre maps -/

include L in
/-- The marked points along a lift. -/
lemma p1kb7_marks (hl : D.l ≠ 0) (hl' : D'.l ≠ 0) {s : EN 0} (hs : s ∈ V) {κ κ' : ℂ}
    (hk : κ' = p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v s) κ) (i : Fin 3) :
    p1Mob (p1ttCg p1ttK1 p1ttK2 (p1ttDm D.l D'.l) (p1ttPar (p1ttA D.l D'.l) v s))
      (p1kbG D'.l κ' i) = p1kbG D.l κ i := by
  obtain ⟨m1, m2, m3⟩ := L.marks hl hl' hs κ
  subst hk
  fin_cases i
  · exact m2
  · exact m1
  · exact m3

include L in
/-- The parameters along a lift are sc-smooth. -/
lemma p1kb7_smooth {U : Set (ET 0)} (hU : IsOpen U) (hUV : ∀ s ∈ U, p1ttJ C hle s ∈ V) :
    IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ × ℂ)) U
      (fun s => p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)) ∧
    IsScSmooth (E := ET) (F := ScBanach.const ℂ) U (fun s => (p1ttJ C hle s).1) ∧
    IsScSmooth (E := ET) (F := EU2) U (fun s => (p1ttJ C hle s).2) ∧
    IsScSmooth (E := ET) (F := EU2) U (fun s => (F (p1ttJ C hle s)).2) := by
  have hUd : IsScDomain ET U := p1nsi_isScDomain hU
  have hVd : IsScDomain EN V := p1nsi_isScDomain L.isOpen
  have hJ := (isScSmooth_p1ttJ C hle).of_subset hUd (subset_univ _)
  have hu : IsScDomain EN univ := isScDomain_univ _
  refine ⟨L.par_smooth.comp hUd hVd hJ hUV, ?_, ?_, ?_⟩
  · exact IsScSmooth.comp hUd hu ((ScBanach.fstOp (ScBanach.const ℂ) EU2).isScSmooth hu) hJ
      fun _ _ => mem_univ _
  · exact IsScSmooth.comp hUd hu ((ScBanach.sndOp (ScBanach.const ℂ) EU2).isScSmooth hu) hJ
      fun _ _ => mem_univ _
  · exact IsScSmooth.comp hUd hu ((ScBanach.sndOp (ScBanach.const ℂ) EU2).isScSmooth hu)
      (L.smooth.comp hUd hVd hJ hUV) fun _ _ => mem_univ _

include h1 hδ in
/-- **The fibre maps along a lift**, near a point over `a = 0`. -/
theorem p1kb7_exists (hC1 : ∀ o, C.A.s0 o = 1)
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hR : P1kaRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hR' : P1kaRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    {M : ℝ} {Vw : Set (ℂ × ℂ)} {N : Set (ℂ × ℂ × ℂ)} (L : LIFT x₀ x₀' v V F)
    (HC : P1ttCoef (v x₀) (p1ttB D.l D'.l) p1ttK1 p1ttK2 p1ttDp (p1ttDm D.l D'.l)
      (p1ttA D.l D'.l) M Vw N)
    (hcb : ∀ s ∈ V, sdnl_cZ s.1 = Complex.exp (2 * Real.pi *
      (p1ttDm D.l D'.l (p1ttPar (p1ttA D.l D'.l) v s) -
        p1ttDp (p1ttPar (p1ttA D.l D'.l) v s))) * sdnl_cZ (p1ttPar (p1ttA D.l D'.l) v s).1)
    {U : Set (ET 0)} (hU : IsOpen U) (hUV : ∀ s ∈ U, p1ttJ C hle s ∈ V) {s₀ : ET 0} (hs₀ : s₀ ∈ U)
    (hP₀ : p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s₀) = ((0 : ℂ), v x₀))
    (ha₀ : (p1ttJ C hle s₀).1 = 0) (hn : ‖(p1ttJ C hle s₀).2‖ < D.r) :
    ∃ (G : Set (ET 0)) (T : ET 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ s₀ ∈ G ∧ G ⊆ U ∧
      P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc C) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ s ∈ G, ((p1ttJ C hle s).1 ≠ 0 → P1kaDisc D.A D'.A
        (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)))
        (p1ttCg p1ttK1 p1ttK2 (p1ttDm D.l D'.l) (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)))
        (p1ttJ C hle s).1 (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)).1) ∧
      ∀ w, P1hnGoal C (p1hnGP (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)).1
          (p1hn10Gm D.A D'.A
            (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s))))
          (p1hn10Gg D.A D'.A
            (p1ttCg p1ttK1 p1ttK2 (p1ttDm D.l D'.l) (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)))))
        (p1hnGM (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)).1
          (p1hn10Gm D.A D'.A
            (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s))))
          (p1hn10Gg D.A D'.A
            (p1ttCg p1ttK1 p1ttK2 (p1ttDm D.l D'.l) (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)))))
        (p1bxMd (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s))))
        (p1bxMd (p1ttCg p1ttK1 p1ttK2 (p1ttDm D.l D'.l)
          (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s))))
        (p1ttJ C hle s).1 (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)).1
        (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1ttJ C hle s).2)
        (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (F (p1ttJ C hle s)).2)
        w (T s w) := by
  obtain ⟨sP, sa, sx, sX⟩ := p1kb7_smooth (hle := hle) L hU hUV
  have hfst : ∀ s ∈ U, (F (p1ttJ C hle s)).1 =
      (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle s)).1 := fun s hs => L.fst _ (hUV s hs)
  obtain ⟨g₀, Λg, h₁, G₀, B, N', Ψp, Ψm, hm, hG₀, Tr, hdisc⟩ := p1kb6_exists_tr C
    (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_isStdNeck C) (p1nb_dense C) (T := D.A) (T' := D'.A) HC
    hU hs₀ sP hP₀ sa sx sX
    (fun s hs => by
      rw [← hfst s hs]
      exact (L.fst_lt _ (hUV s hs)).trans_le (saA1_le_half (p1nb_glueCharts C)))
    (fun s hs => by rw [← hfst s hs]; exact L.zero_iff _ (hUV s hs))
    (fun s hs => hcb _ (hUV s hs)) fun s hs => p1kb7_rel L (hUV s hs)
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg (p1nb_isStdNeck C) C.δ C.h0 C.hmono (h1 _) (h1 _) hδ
  obtain ⟨As, rb, hAs, hrb, k1, k2⟩ := hR.pair hR'
  have hsm : ∀ᶠ y in 𝓝 (p1ttJ C hle s₀).2,
      P1bxSmN C.δ C.h0 C.hmono (p1nb_isStdNeck C) (p1nb_dense C) y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn] with y hy
    obtain ⟨ζ, z1, z2⟩ := hN y hy
    exact ⟨ζ, _, z1, z2⟩
  obtain ⟨G, T, g1, g2, g3, g4, g5⟩ := p1hn_exists C hC1 hAs (p1nb_isStdNeck C) (p1nb_dense C)
    (p1nb_glueCharts C) h1 (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) h1 Tr hb₀ hbs
    hrb hm ha₀ (k1 _ hn) (k2 _ (L.snd_mem _ (hUV s₀ hs₀))) hsm
  exact ⟨G, T, g1, g2, g3.trans hG₀, g4, fun s hs => ⟨hdisc s (g3 hs), g5 s hs⟩⟩

include h1 in
/-- There is at most one isomorphism between two objects of the charts. -/
lemma p1kb7_uniq (y : OT) {α : StableMap omS2 3 3 (C.δ 0)}
    (g g' : (p1hgObj h (p1hgParC hle hE y)).Iso α) : g = g' := by
  have e := p1hg_iso_eq h _ _ h1 (g.trans g'.symm) (StableMap.Iso.refl _)
  have e2 : (g.trans g'.symm).trans g' = (StableMap.Iso.refl _).trans g' := by rw [e]
  refine StableMap.Iso.ext fun x => ?_
  have e3 := congrArg (fun k : (p1hgObj h (p1hgParC hle hE y)).Iso α => k.φ.φ x) e2
  exact (g'.φ.φ.apply_symm_apply (g.φ.φ x)).symm.trans e3

/-- The coordinates of the image of a lift. -/
lemma p1kb7_coord (L : LIFT x₀ x₀' v V F) {z z' : ET 0} (hz : p1ttJ C hle z ∈ V)
    (e : z' = p1hu4F hle D D' v F z) :
    p1kbK D' z' = p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle z)) (p1kbK D z) ∧
    z'.1.2 p1nbJ = (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle z)).1 := by
  subst e
  constructor
  · change D'.κ₀ + (p1hu4F hle D D' v F z).1.1 = _
    rw [p1ttFm_par]
    exact add_sub_cancel _ _
  · rw [p1ttFm_par]
    exact L.fst _ hz

include h1 hδ in
/-- **The fibre maps between two charts at twisted triple points and the forms**, near a point over
`a = 0`. -/
theorem p1kb7_forms (hC1 : ∀ o, C.A.s0 o = 1)
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (hR : P1kaRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hR' : P1kaRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (hEc : P1TripEc C) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
    (x : OT) (x' : OT') (hx : x.1.1.2 = 0)
    (hi : Nonempty ((p1hgObj h (p1hgParC hle hE x)).Iso (p1hgObj h' (p1hgParC hle hE x')))) :
    ∃ (G : Set (ET 0)) (b : ET 0 → ℂ × (Fin sphTree2.k → ℂ))
      (T : ET 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ x.1 ∈ G ∧
      IsScSmooth (E := ET) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) G b ∧ b x.1 = x'.1.1 ∧
      P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc C) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ (y : OT) (y' : OT'), y.1 ∈ G →
        Nonempty ((p1hgObj h (p1hgParC hle hE y)).Iso (p1hgObj h' (p1hgParC hle hE y'))) →
        y'.1.1 = b y.1 ∧
        ∀ (g : (p1hgObj h (p1hgParC hle hE y)).Iso (p1hgObj h' (p1hgParC hle hE y')))
          (w : (ntFib C) 0) (ζ : Form E2 (p1hgObj h (p1hgParC hle hE y)).dom),
          P1kbOut C D.A (p1kbZ D.l (p1kbK D y.1)) (p1kbQ (y.1.1.2 p1nbJ) D.l (p1kbK D y.1))
            (y.1.1.2 p1nbJ) (ntKEta C y.1.2) w (p1hgObj h (p1hgParC hle hE y)) ζ →
          P1kbInt C D'.A (p1kbZ D'.l (p1kbK D' y'.1)) (p1kbQ (y'.1.1.2 p1nbJ) D'.l (p1kbK D' y'.1))
            (y'.1.1.2 p1nbJ) (ntKEta C y'.1.2) (T y.1 w) (p1hgObj h' (p1hgParC hle hE y'))
            (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨v, V, F, M, Vw, N, L, HC, hP₀, hcb, hxU, hxx⟩ :=
    p1kb7_lift hEc h1 h h' hδ hW hN hN' x x' hx hi
  obtain ⟨hUo, hUs⟩ := p1hu4_domU_smooth (hle := hle) hEc L
  have hUV : ∀ s ∈ p1hu4U hle D D' v V F, p1ttJ C hle s ∈ V := fun s hs => hs.1
  have ha₀ : (p1ttJ C hle x.1).1 = 0 := congrFun hx p1nbJ
  obtain ⟨G, T, g1, g2, g3, g4, g5⟩ := p1kb7_exists h1 hδ hC1 hN hR hR' L HC hcb hUo hUV hxU hP₀
    ha₀ (p1hg_norm_lt (p1hgParC hle hE x))
  have hGd : IsScDomain ET G := p1nsi_isScDomain g1
  have hu : IsScDomain ET univ := isScDomain_univ _
  refine ⟨G, fun z => (p1hu4F hle D D' v F z).1, T, g1, g2, ?_, congrArg Prod.fst hxx, g4,
    fun y y' hy hyy => ?_⟩
  · exact IsScSmooth.comp hGd hu ((ScBanach.prodFstOp (ScBanach.const _) (ntEuSc C)).isScSmooth hu)
      (hUs.of_subset hGd g3) fun _ _ => mem_univ _
  have hyU := g3 hy
  have hyV := hUV _ hyU
  have e := p1kb7_image hEc h h' L y y' hyU hyy h1
  refine ⟨congrArg Prod.fst e, fun g w ζ hζ => ?_⟩
  obtain ⟨hk, ha⟩ := p1kb7_coord L hyV e
  have hJ : (p1ttJ C hle y'.1).2 = (F (p1ttJ C hle y.1)).2 := by
    rw [e]; exact p1ttJ_Fm_snd (p1hu4_mem_ntEu hEc L hyV)
  obtain ⟨hd, H⟩ := g5 y.1 hy
  have R := p1kb7_rel L hyV
  have hz : (p1ttJ C hle y.1).1 = 0 ↔ (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle y.1)).1 = 0 := by
    rw [← L.fst _ hyV]; exact L.zero_iff _ hyV
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h (p1hgParC hle hE y))
  have hl' := p1tco_lam_ne_zero (p1hgOK_lam h' (p1hgParC hle hE y'))
  have hmk := p1kb7_marks L hl hl' hyV hk
  have hη' : ntKEta C y'.1.2 = p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (F (p1ttJ C hle y.1)).2 := by
    rw [← p1bw_kEta C hle, ← hJ]; rfl
  have hη : ntKEta C y.1.2 = p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1ttJ C hle y.1).2 := (p1bw_kEta C hle _).symm
  have h2 : ‖(p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle y.1)).1‖ < 1 / 2 := by
    rw [← ha]; exact p1hg_a_half (p1hgParC hle hE y')
  have hQ' := fun k => p1kbQ_inj (a := y'.1.1.2 p1nbJ) k (p1hg_a_half (p1hgParC hle hE y'))
    (p1hgOK_lam h' (p1hgParC hle hE y'))
  rw [hη] at hζ
  rw [hη', ha]
  rw [ha] at hQ'
  refine p1kb7_out_int C (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_isStdNeck C) (p1nb_dense C)
    (fun g g' => p1kb7_uniq h1 h y g g') R hz (p1hg_a_half (p1hgParC hle hE y)) h2 hd
    (fun k => p1tt_cf_zero_at (hz.1 k))
    (fun k => by rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at (hz.1 k))
    (p1kbZ_adm (p1hgOK_lam h' (p1hgParC hle hE y'))) hQ' (fun _ i => ?_) (fun k i => ?_) (H w) hζ g
  · exact congrArg Sum.inr (hmk i)
  · exact (R.conj k _).trans (congrArg _ (hmk i))

end Pair

/-! ## 4. The bundles at the nodal points -/

/-- A function on the nodes of the tree with one node. -/
lemma p1kb7_const (a : Fin sphTree2.k → ℂ) : (fun _ => a p1nbJ) = a :=
  funext fun j => by rw [p1nb_fin_eq j]

section Half

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D D' : P1hgDat}
  (F : P1hyFit C D) (F' : P1hyFit C D')
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')
  (hδ : ∀ m, C.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
  (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
  (hR : P1kaRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
  (hR' : P1kaRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)

set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
set_option hygiene false in
local notation "OT" => p1hgO C isCutoff_stdCutoff D
set_option hygiene false in
local notation "OT'" => p1hgO C isCutoff_stdCutoff D'

/-- The projections of the family are idempotent at the points of the chart. -/
lemma p1kb7_P_idem (x : OT) (ζ : (ntFib C) 0) :
    (p1bcTFam C).P x.1.1 0 ((p1bcTFam C).P x.1.1 0 ζ) = (p1bcTFam C).P x.1.1 0 ζ := by
  rw [p1hy_P (p1hy_mem_O x.2).1.le]
  exact p1b3Rho_idem C _ _

include F' in
/-- The parameters of a point over `a = 0` are in the ball of the family. -/
lemma p1kb7_lt (hle : P1NBLe C) (hE : P1TripObjE0 C) (x' : OT') (h0 : x'.1.1.2 = 0) :
    ‖x'.1.1‖ < (p1bcTFam C).r := by
  have hk : D'.κ₀ + x'.1.1.1 ∈ ball D'.κ₀ D'.t := (p1hgParC hle hE x').mem
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at hk
  change ‖x'.1.1‖ < 1
  rw [Prod.norm_def, h0, norm_zero]
  exact max_lt (hk.trans_le F'.ht) one_pos

include hEc h1 hδ hW hN hN' hR hR' in
/-- **The fibre maps between two charts at twisted triple points** near a nodal point are the
pull-back of the `(0,1)`-forms. -/
theorem p1kb7_half (x : ULift.{1} OT) (x' : ULift.{1} OT') (hx : x.down.1.1.2 = 0)
    (hx' : x'.down.1.1.2 = 0)
    (hi : Nonempty ((p1hyOb hle hE h x.down).Iso (p1hyOb hle hE h' x'.down))) :
    P1kaHalf (W := ntEuSc C) (Φ := p1bcTFam C)
      (fun y : ULift.{1} OT => p1hyOb hle hE h y.down)
      (fun y v ζ => (p1hyAt F hle hE h y.down).Rep v ζ)
      (W' := ntEuSc C) (Φ' := p1bcTFam C)
      (fun y : ULift.{1} OT' => p1hyOb hle hE h' y.down)
      (fun y v ζ => (p1hyAt F' hle hE h' y.down).Rep v ζ) x := by
  obtain ⟨G₀, b, T, g1, g2, g3, g4, g5, g6⟩ :=
    p1kb7_forms h1 h h' hδ F.hs0 hN hN' hR hR' hEc hW x.down x'.down hx hi
  set G : Set (ET 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < (p1bcTFam C).r} with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x.down.1 ∈ G := ⟨g2, by
    change ‖b x.down.1‖ < (p1bcTFam C).r
    rw [g4]; exact p1kb7_lt F' hle hE x'.down hx'⟩
  have hGd := p1nsi_isScDomain (Y := ET) hGo
  have hP := p1by_fib_P (V' := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc C) (p1bcTFam C) hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => ((p1bcTFam C).P (b q) 0 : (ntFib C) 0 →L[ℝ] (ntFib C) 0).comp (T q), hGo,
    hxG, P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change (p1bcTFam C).P y'.down.1.1 0 ((p1bcTFam C).P (b y.down.1) 0 (T y.down.1 ζ)) =
      (p1bcTFam C).P (b y.down.1) 0 (T y.down.1 ζ)
    rw [← k1]
    exact p1kb7_P_idem (D := D') y'.down _
  · obtain ⟨m1, m2⟩ := p1kb5_out F hle hE h y.down v ζ hv
    refine p1kb5_in F' hle hE h' y'.down (T y.down.1 v.1.down) (t v) _ ?_ ⟨fun z => ?_, ?_⟩
    · refine (ht v).trans ?_
      change (p1bcTFam C).P (b y.down.1) 0 (T y.down.1 v.1.down) = _
      rw [← k1, p1hy_P (p1hy_mem_O y'.down.2).1.le]
      exact congrArg (fun a => p1b3Rho C a 0 (T y.down.1 v.1.down)) (p1kb7_const _).symm
    · have k := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hyOb hle hE h y.down).u (f.symm.φ.φ z) = (p1hyOb hle hE h' y'.down).u z :=
        f.symm.comm z
      rw [e] at k
      exact k
    · exact k2 f _ ζ m2

variable {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  (hs' : p1hgOb C hle hE isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)

include hEc h1 hδ hW hN hN' hR hR' haut haut' hs hs' in
/-- The comparison at the nodal points, for the bundles over the retracts. -/
theorem p1kbT_TT_zero (q : ULift.{1} OT) (q' : ULift.{1} OT') (hq : q.down.1.1.2 p1nbJ = 0)
    (hi : Nonempty ((p1hyOb hle hE h q.down).Iso (p1hyOb hle hE h' q'.down))) :
    P1zbLocAt (p1kbT hle hE F h) (p1kbT hle hE F' h') q q' := by
  have hq2 : q.down.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact hq
  have hq' : q'.down.1.1.2 p1nbJ = 0 :=
    (p1hu3_type h h' (p1hgParC hle hE q.down) (p1hgParC hle hE q'.down) hi.some).1 hq
  have hq2' : q'.down.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact hq'
  exact p1ka_locAt_of_halves (p1kbT_good hle hE h1 F h haut hs)
    (p1kbT_good hle hE h1 F' h' haut' hs')
    (p1hu4_locAt (h1 := h1) (hδ := hδ) (hW := hW) hEc h h' hN hN' q q' hq2 hi)
    (p1kb7_half hle hE hEc h1 F F' h h' hδ hW hN hN' hR hR' q q' hq2 hq2' hi)
    (p1kb7_half hle hE hEc h1 F' F h' h hδ hW hN' hN hR' hR q' q hq2' hq2
      (hi.map fun f => f.symm))

include hEc hδ hW hR hR' in
/-- **The bundles with forms over two charts at twisted triple points are locally comparable at
every pair of isomorphic objects**, for all twists and all positions of the marked points. -/
theorem p1kb_TT (hrr : P1kbRad C D.r) (hrr' : P1kbRad C D'.r) :
    P1zbLoc (p1hyBd F hle hE h1 h haut hs).toB (p1hyBd F' hle hE h1 h' haut' hs').toB := by
  intro q q' hi
  by_cases hq : (ULift.down q : OT).1.1.2 p1nbJ = 0
  · exact p1kbT_TT_zero hle hE hEc h1 F F' h h' hδ hW hrr.rad.neck hrr'.rad.neck hR hR' haut haut'
      hs hs' q q' hq hi
  · exact p1kb_TT_ne hle hE hEc h1 F F' h h' hrr hrr' haut haut' hs hs' q q' hq hi

end Half

end GWMemoir
