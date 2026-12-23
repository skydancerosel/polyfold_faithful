import GWMemoir.P1Hl5
import GWMemoir.P1Hg4

/-!
# The condition of the closure theorem for the charts at the twisted triple points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for the
charts `(λ, a, η) ↦ p1hgObj h (κ₀ + λ, a, η)` of `GWMemoir.P1Hg2`, `GWMemoir.P1Hg4`: the three
marked points lie on the ghost sphere and move with `κ₀ + λ`.

* `p1hl_nt_eta_proj`, `p1hl_nt_gl_proj`: the splicing projection of the tree with one node keeps the
  glued maps;
* `p1hl_hg_lim`: let `(λ_n, a_n, η_n)` be points of `O` with `a_n ≠ 0`, `(λ_n, a_n) → (λ, a)` and
  `η_n ⇀ w`; then the object at `(λ, a, π_a w)` is the limit of the objects at `(λ_n, a_n, η_n)`;
* `p1hl_hg_ball`: near a point of `O` the points `(λ, a, π_a w)` are in `O` and near the point;
* **`p1hl_hg`**: the charts satisfy `P1hlChart`, at the points with nodes and at the points without.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The splicing projection of the tree with one node -/

section Proj

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ηC" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

omit hβ in
/-- The reinsertion of the tree at its node is the one of `twoSpheres`. -/
lemma p1hl_nt_ins (k : Fin (Module.finrank ℝ E2)) (x : (Neck.scPair C.δ C.h0 C.hmono) 0) :
    ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k x =
      saIns (ntA2 C) C.δ C.h0 C.hmono (ntSpSig_nonneg C) 0 k x := by
  rw [p1nb_ntNodeX, p1nb_ntNodeY]
  rfl

/-- **The blocks of `π_a v`** for the tree with one node. -/
lemma p1hl_nt_proj_val (a : Fin sphTree2.k → ℂ) (v : (ntEuSc C) 0) :
    (ntProj C hβ a v).1 = v.1 + ∑ k, ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C)
      (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k
      (Neck.spl249_proj C.δ C.h0 C.hmono hβ (a p1nbJ) (ntSpPair C p1nbJ k 0 v) -
        ntSpPair C p1nbJ k 0 v) := by
  rw [ntProj_apply, Finset.sum_eq_single p1nbJ
    (fun j _ hj => absurd (p1nb_fin_eq j) hj) (fun hj => absurd (Finset.mem_univ _) hj),
    ntSpD_apply]
  exact congrArg (v.1 + ·)
    (map_sum (((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) 0).subtypeL) _ _)

omit hβ in
/-- **The reinsertions at the node are represented by sections** of `twoSpheres` in the fixed
plane. -/
lemma p1hl_nt_sum_sec (z : Fin (Module.finrank ℝ E2) → (Neck.scPair C.δ C.h0 C.hmono) 0) :
    ∃ ζ : Section E2 twoSpheres, IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) ζ ∧
      IsMatchingSection twoSpheres ζ ∧
      IsRep (A := ntA2 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ζ
        (∑ k, saIns (ntA2 C) C.δ C.h0 C.hmono (ntSpSig_nonneg C) 0 k (z k)) := by
  have h1 : (∑ k, ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A p1nbJ)
      (ntNodeY C.A p1nbJ) 0 k (z k)) ∈ sectionSpace C.A C.δ C.h0 C.hmono :=
    Submodule.sum_mem _ fun k _ =>
      ntIns_mem_sectionSpace (ntSpSig_nonneg C) (ntNodeX_ne_ntNodeY C.A p1nbJ) k C.hG
        sphTree2.chartsOnto (nt_pairClosed C.A p1nbJ)
        (ntExists_farBound sphTree2.chartsOnto C.hG).choose_spec (ntSpSig_far C) (ntSpSig_one C) _
  rw [sectionSpace_eq_sectionsSub continuous_const] at h1
  obtain ⟨ζ, hc, hm, hr⟩ := h1
  have e : (∑ k, ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A p1nbJ)
      (ntNodeY C.A p1nbJ) 0 k (z k)) =
      ∑ k, saIns (ntA2 C) C.δ C.h0 C.hmono (ntSpSig_nonneg C) 0 k (z k) :=
    Finset.sum_congr rfl fun k _ => p1hl_nt_ins C k _
  rw [e] at hr
  exact ⟨ζ, hc, p1nb_isMatching_iff.1 hm, fun i k => hr.1 i k, fun j k => hr.2 j k⟩

/-- **`η_{π_a v} = η_v + Γ ζ`** for the splicing of the tree with one node: the glued function of
`ζ`
vanishes and `Γ ζ = 0` off the caps of the node. -/
theorem p1hl_nt_eta_proj (h1 : ∀ j, (ntA2 C).s0 j = 1) {a : Fin sphTree2.k → ℂ}
    (ha0 : a p1nbJ ≠ 0) (h : ‖a‖ < ntSpA1 C) (v : (ntEuSc C) 0) : ∃ ζ : Section E2 twoSpheres,
      glue β (glLength (a p1nbJ)) (glTwist (a p1nbJ)) (nodeU_pair nodeU_stdDisks ζ) = 0 ∧
      (∀ x : S22, ¬ nodeSa_disc (Sum.elim id id x) → p1NLift ζ x = 0) ∧
      ∀ x, ηC (p1nbIncl C hle (ntProj C hβ a v)) x = ηC (p1nbIncl C hle v) x + p1NLift ζ x := by
  have h' : ‖a p1nbJ‖ < ntSpA1 C := ntSp_coord C h p1nbJ
  have h2 := ntSpA1_half C h'
  set z : Fin (Module.finrank ℝ E2) → (Neck.scPair C.δ C.h0 C.hmono) 0 := fun k =>
    Neck.spl249_proj C.δ C.h0 C.hmono hβ (a p1nbJ) (ntSpPair C p1nbJ k 0 v) -
      ntSpPair C p1nbJ k 0 v with hzdef
  have hz : ∀ k, (Phi C.δ C.h0 C.hmono hβ (Neck.two_le_glLength ha0 h2) (glTwist (a p1nbJ)) 0
      (z k)).1 = 0 := by
    intro k
    rw [hzdef]
    dsimp only
    rw [Neck.spl249_proj_apply, piSc_of_mem hβ ⟨ha0, h2⟩, map_sub]
    exact (Prod.fst_sub _ _).trans (by rw [glue_piLvl, sub_self])
  set W : (blocks (ntA2 C) C.δ C.h0 C.hmono) 0 :=
    ∑ k, saIns (ntA2 C) C.δ C.h0 C.hmono (ntSpSig_nonneg C) 0 k (z k) with hW
  have hval : (p1nbIncl C hle (ntProj C hβ a v)).1 = (p1nbIncl C hle v).1 + W :=
    (p1hl_nt_proj_val C hβ a v).trans (congrArg (v.1 + ·) (Finset.sum_congr rfl fun k _ =>
      p1hl_nt_ins C k _))
  have hW0 : W.1 = 0 := by
    refine Finset.sum_induction _ (fun w : (blocks (ntA2 C) C.δ C.h0 C.hmono) 0 => w.1 = 0)
      (fun w w' e e' => ?_) rfl fun k _ => rfl
    exact (congrArg₂ (· + ·) e e').trans (add_zero _)
  obtain ⟨ζ, hc, hm, hr⟩ := p1hl_nt_sum_sec C z
  obtain ⟨g1, g2, g3, g4⟩ := p1n_transfer (p1nb_isStdNeck C) C.δ C.h0 C.hmono hc hm hr hW0
  refine ⟨ζ, p1hl_ins_glue hβ (p1nb_isStdNeck C) h1 ha0 h2 (ntSpSig_nonneg C)
    (ntSpA1_len C ha0 h') hz (p1n_cont_of_const hc) hr, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := p1hl_core_disc (p1nb_isStdNeck C) h1 hx
    exact g4 i x hi
  · obtain ⟨e1, -, e3, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle v)
    have e := p1NEta_eq (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (x := p1nbIncl C hle (ntProj C hβ a v))
      (e1.add g1) (by rw [hval]; exact e3.add g3)
    exact congrFun e x

/-- **The splicing projection of the tree keeps the glued map.** -/
theorem p1hl_nt_gl_proj (h1 : ∀ j, (ntA2 C).s0 j = 1) {a : Fin sphTree2.k → ℂ}
    (ha0 : a p1nbJ ≠ 0) (h : ‖a‖ < ntSpA1 C) (v : (ntEuSc C) 0) {d : ℝ}
    {ζ₁ ζ₂ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (ηC (p1nbIncl C hle v)) ζ₁)
    (hN' : P1NGluNeck 1 d (ηC (p1nbIncl C hle (ntProj C hβ a v))) ζ₂) (y : S2) :
    p1NGl β (a p1nbJ) (p1NPre p1NLoc (ηC (p1nbIncl C hle (ntProj C hβ a v)))) y =
      p1NGl β (a p1nbJ) (p1NPre p1NLoc (ηC (p1nbIncl C hle v))) y := by
  obtain ⟨ζ, hζ, hoff, he⟩ := p1hl_nt_eta_proj C hle hβ h1 ha0 h v
  exact p1hl_gl_add hβ ha0 (ntSpA1_half C (ntSp_coord C h p1nbJ)) hζ hoff he hN hN' y

/-- **`(a, x) ↦ π_a x` is continuous** on `‖a‖ < a₁(C)`. -/
lemma p1hl_nt_proj_continuousAt {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (o : (Fin T.k → ℂ) × (ntEuSc C) 0) (ho : ‖o.1‖ < ntSpA1 C) :
    ContinuousAt (fun x : (Fin T.k → ℂ) × (ntEuSc C) 0 => ntProj C hβ x.1 x.2) o := by
  have h : ContinuousOn (fun p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 =>
      ntProj C hβ p.1 p.2) (parU (Fin T.k → ℂ) (ntEuSc C) (ntSpA1 C)) :=
    (ntProj_isScSmooth C hβ 0).isSc0.continuousOn_base
  have hopen : IsOpen (parU (Fin T.k → ℂ) (ntEuSc C) (ntSpA1 C)) :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  exact h.continuousAt (x := o) (hopen.mem_nhds ho)

omit hβ in
/-- **Weak limits in `E_c`**, for every tree. -/
theorem p1hl_WL_ntEu {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (l : Ultrafilter ℕ) : P1pqWL l ((ntEuSc C) 0) :=
  p1pq_WL_sub (p1pq_WL_blocks (l := l) C.A C.δ C.h0 C.hmono)
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) 0)
    ((blocks C.A C.δ C.h0 C.hmono).isClosed_levelSub (nt_isScSubspace_Eu C).isClosed 0)

/-- The inclusion `E_c ⊆ E_{u₀}` as a continuous linear map. -/
def p1hlIncl : (ntEuSc C) 0 →L[ℝ] (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0 :=
  LinearMap.mkContinuous
    { toFun := p1nbIncl C hle
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
        rw [one_mul]; exact (p1nb_norm_incl C hle x).le

end Proj

/-! ## 2. The objects -/

section Chart

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  {β : ℝ → ℝ} {hβ : IsCutoff β} {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "ηC" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

local notation "OO" => p1hgO C hβ D

/-- The object of a point of `O`. -/
local notation "ob" => fun z : OO => p1hgObj h (p1hgParC hle hE z)

/-- The conditions of a point of `O`. -/
lemma p1hl_hg_mem {z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0} :
    z ∈ p1hgO C hβ D ↔ D.κ₀ + z.1.1 ∈ ball D.κ₀ D.t ∧ (‖z.1.2‖ < ntSpA1 C ∧
      ntProj C hβ z.1.2 z.2 = z.2 ∧ ‖z.2‖ < D.r) ∧ ‖z.1.2‖ < saA1 (p1nb_glueCharts C) ∧
        ‖z.1.2‖ < D.s := by
  change (z ∈ p1tuO C hβ _ D.κ₀ D.r ∧ ‖z.1.2‖ < D.s) ↔ _
  rw [p1tuO_mem_iff C hβ, ntO_mem_iff C hβ]
  tauto

/-- **The object of a glued point** as a marked sphere. -/
lemma p1hl_hg_read (z : OO) (ha0 : z.1.1.2 p1nbJ ≠ 0) :
    P1pqRead (ob z) (p1hfMapSa D.A β (z.1.1.2 p1nbJ) (ηC (p1nbIncl C hle z.1.2)))
      (nodeSaMarkM (z.1.1.2 p1nbJ) (p1pqZT D.l (D.κ₀ + z.1.1.1))
        fun _ => p1TripMarked_core (p1hgOK_lam h (p1hgParC hle hE z)) _) := by
  have h' := p1hgObj_ne_dom_u h (p1hgParC hle hE z) ha0
  exact ⟨_, h'.1.trans (p1TripDomSaF_eq_sph _ _ (p1hgOK_lam h (p1hgParC hle hE z))), h'.2⟩

/-- The points of `O` without nodes. -/
lemma p1hl_hg_ne (z : OO) (hz : (ob z).dom.nodes = ∅) : z.1.1.2 p1nbJ ≠ 0 := fun ha0 => by
  have h1 := (p1hg_dom C hle hE hβ h z).1 (funext fun j => by rw [p1nb_fin_eq j]; exact ha0)
  have h2 := congrArg ncard hz
  rw [ncard_empty] at h2
  exact absurd (h1.symm.trans h2) (by norm_num)

/-- **The object at `(λ, a, π_a w)` is the limit of the objects at `(λ_n, a_n, η_n)`** for
`λ_n → λ`, `a_n → a`, `η_n ⇀ w`. -/
theorem p1hl_hg_lim (h1 : ∀ j, (ntA2 C).s0 j = 1) {l : Ultrafilter ℕ} {p : ℕ → OO}
    (hp : ∀ n, (p n).1.1.2 p1nbJ ≠ 0) {q : OO} {w : (ntEuSc C) 0} (hw : ‖w‖ < D.r)
    (hk : Tendsto (fun n => (p n).1.1.1) l (𝓝 q.1.1.1))
    (ha : Tendsto (fun n => (p n).1.1.2 p1nbJ) l (𝓝 (q.1.1.2 p1nbJ)))
    (hv : P1pqWk l (fun n => (p n).1.2) w) (hq : q.1.2 = ntProj C hβ q.1.1.2 w) :
    P1hlLim l (fun n => ob (p n)) (ob q) := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  have hlt : ∀ z : OO, ‖z.1.1.2 p1nbJ‖ < D.s := fun z => (p1hgParC hle hE z).lt
  have hah : ∀ z : OO, ‖z.1.1.2 p1nbJ‖ < 1 / 2 := fun z => p1hg_a_half (p1hgParC hle hE z)
  have hth : ∀ n, Real.exp (-Real.pi * glLength ((p n).1.1.2 p1nbJ)) ≤ p1hfRho D.s₁ := fun n =>
    hR.exp_le (hp n) (hlt (p n))
  have hvr : ∀ n, ‖p1nbIncl C hle (p n).1.2‖ ≤ D.r := fun n =>
    (p1hg_norm_lt (p1hgParC hle hE (p n))).le
  have hv' : P1pqWk l (fun n => p1nbIncl C hle (p n).1.2) (p1nbIncl C hle w) :=
    p1pq_wk_comp hv (p1hlIncl C hle)
  have hw' : ‖p1nbIncl C hle w‖ < D.r := (p1nb_norm_incl C hle w).trans_lt hw
  have hlam := p1hgOK_lam h (p1hgParC hle hE q)
  refine P1hlLim.of (fun n => p1hl_hg_read hle hE h (p n) (hp n)) ?_
  by_cases ha0 : q.1.1.2 p1nbJ = 0
  · right
    have ha0' : q.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact ha0
    rw [ha0] at ha
    rw [ha0', ntProj_zero] at hq
    have hz := p1hgObj_zero_dom_u h (p1hgParC hle hE q) ha0
    have hne : ∃ y y', p1hfMap0 D.A (ηC (p1nbIncl C hle w)) (Sum.inl y) ≠
        p1hfMap0 D.A (ηC (p1nbIncl C hle w)) (Sum.inl y') := by
      by_contra hc
      push Not at hc
      have h3 := (p1hg_obj_area0 hR C.hδ0 hw').1 (pt 0)
      rw [p1pq_area_zero twoSpheres (p1hfMap0 D.A (ηC (p1nbIncl C hle w)))
        (A := range (Sum.inl : S2 → S22))
        (q := p1hfMap0 D.A (ηC (p1nbIncl C hle w)) (Sum.inl (pt 0)))
        isClopen_range_inl (mem_range_self _) (by rintro _ ⟨y, rfl⟩; exact hc y (pt 0))] at h3
      exact p1soA_pos.ne h3
    refine p1hl_tw_zero (T := D.A) C.hδ0 hβ hR.rad hR.flat hp (fun n => hah (p n)) hth hvr hv'
      hw' (z := fun n => p1pqZT D.l (D.κ₀ + (p n).1.1.1))
      (fun n i => p1TripMarked_core (p1hgOK_lam h (p1hgParC hle hE (p n))) _)
      (z₀ := p1pqZT D.l (D.κ₀ + q.1.1.1))
      ((p1TripMarked_adm_lam hlam).inj.comp p1TripLab.injective)
      (p1pq_markT l (hk.const_add _) hlam) ha (p1pq_oneT _ _) hne
      (hn := fun i => (p1TripMarked_adm_lam hlam).not_nodal _) ?_ ?_
    · exact hz.1
    · rw [← hq]; exact hz.2
  · left
    have hmem := (p1hl_hg_mem (C := C)).1 q.2
    refine p1hl_tw_ne (T := D.A) C.hδ0 hβ hR.rad hR.flat hp (fun n => hah (p n)) hth hvr hv'
      hw' (z := fun n => p1pqZT D.l (D.κ₀ + (p n).1.1.1))
      (fun n i => p1TripMarked_core (p1hgOK_lam h (p1hgParC hle hE (p n))) _)
      (z₀ := p1pqZT D.l (D.κ₀ + q.1.1.1))
      ((p1TripMarked_adm_lam hlam).inj.comp p1TripLab.injective)
      (p1pq_markT l (hk.const_add _) hlam) ha0 (hah q) (hR.exp_le ha0 (hlt q)) ha
      (fun i => p1TripMarked_core hlam _) ?_
    have hr := p1hl_hg_read hle hE h q ha0
    have hqr : ‖p1nbIncl C hle q.1.2‖ < D.r := p1hg_norm_lt (p1hgParC hle hE q)
    rw [hq] at hr hqr
    obtain ⟨ζ₁, hN⟩ := (hR.rad.glu _ hw').neck
    obtain ⟨ζ₂, hN'⟩ := (hR.rad.glu _ hqr).neck
    have eq1 : p1hfMapSa D.A β (q.1.1.2 p1nbJ) (ηC (p1nbIncl C hle (ntProj C hβ q.1.1.2 w))) =
        p1hfMapSa D.A β (q.1.1.2 p1nbJ) (ηC (p1nbIncl C hle w)) := funext fun y =>
      congrArg (p1Mob _) (p1hl_nt_gl_proj C hle hβ h1 ha0 hmem.2.1.1 w hN hN' _)
    rw [eq1] at hr
    exact hr

omit h in
/-- **Near a point of `O`** the points `(λ, a, π_a w)` are in `O`, and near the point. -/
theorem p1hl_hg_ball (o : OO) {N : Set OO} (hN : N ∈ 𝓝 o) : ∃ ε > 0,
    ∀ (k : ℂ) (a : Fin sphTree2.k → ℂ) (w : (ntEuSc C) 0), ‖k - o.1.1.1‖ ≤ ε → ‖a - o.1.1.2‖ ≤ ε →
      ‖w - o.1.2‖ ≤ ε → ‖w‖ < D.r ∧ ∃ q ∈ N, q.1.1.1 = k ∧ q.1.1.2 = a ∧
        q.1.2 = ntProj C hβ a w := by
  obtain ⟨N', hN', hNN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  obtain ⟨m1, ⟨m2, m3, m4⟩, m5, m6⟩ := (p1hl_hg_mem (C := C)).1 o.2
  let F : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 → (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 :=
    fun x => (x.1, ntProj C hβ x.1.2 x.2)
  let o' : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 := o.1
  have hF2 : ContinuousAt (fun x : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 =>
      ntProj C hβ x.1.2 x.2) o' :=
    ContinuousAt.comp (f := fun x : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 => (x.1.2, x.2))
      (p1hl_nt_proj_continuousAt hβ C (o'.1.2, o'.2) m2)
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hF : ContinuousAt F o' := continuous_fst.continuousAt.prodMk hF2
  have hFo : F o' = o' := Prod.ext rfl m3
  have c1 : Continuous fun x : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 => D.κ₀ + x.1.1 :=
    continuous_const.add (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun x : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 => ‖x.1.2‖ :=
    (continuous_snd.comp continuous_fst).norm
  have hrn : {x : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0 | ‖x.2‖ < D.r} ∈ 𝓝 o' :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds m4
  have hall := inter_mem (inter_mem ((isOpen_ball.preimage c1).mem_nhds m1)
      (inter_mem ((isOpen_lt c2 continuous_const).mem_nhds m2)
        (inter_mem ((isOpen_lt c2 continuous_const).mem_nhds m5)
          ((isOpen_lt c2 continuous_const).mem_nhds m6))))
    (inter_mem hrn (hF.preimage_mem_nhds (by rw [hFo]; exact inter_mem hrn hN')))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hall
  refine ⟨ε, hε, fun k a w hk ha hw => ?_⟩
  have hx : (((k, a), w) : (ℂ × (Fin sphTree2.k → ℂ)) × (ntEuSc C) 0) ∈ closedBall o' ε := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    exact max_le (max_le hk ha) hw
  obtain ⟨⟨g1, g2, g3, g4⟩, g5, g6, g7⟩ := hball hx
  exact ⟨g5, ⟨F ((k, a), w), (p1hl_hg_mem (C := C)).2 ⟨g1, ⟨g2,
    DFunLike.congr_fun (ntProj_idem C hβ g2) w, g6⟩, g3, g4⟩⟩, hNN g7, rfl, rfl, rfl⟩

/-- **The charts at the twisted triple points satisfy the condition of the closure theorem**, at
every point: the objects of `O`. -/
theorem p1hl_hg (h1 : ∀ j, (ntA2 C).s0 j = 1) : P1hlChart (ob) := fun o => by
  have c0 : Continuous fun x : OO => x.1.1 := continuous_fst.comp continuous_subtype_val
  have c1 : Continuous fun x : OO => x.1.1.1 := continuous_fst.comp c0
  have c2 : Continuous fun x : OO => x.1.1.2 := continuous_snd.comp c0
  have c3 : Continuous fun x : OO => x.1.2 := continuous_snd.comp continuous_subtype_val
  constructor
  · refine ⟨univ, isOpen_univ, mem_univ _, fun l p _ hp hpq => ?_⟩
    obtain ⟨-, ⟨-, m3, m4⟩, -, -⟩ := (p1hl_hg_mem (C := C)).1 o.2
    exact p1hl_hg_lim hle hE h h1 (fun n => p1hl_hg_ne hle hE h _ (hp n)) m4
      ((c1.tendsto _).comp hpq) ((((continuous_apply p1nbJ).comp c2).tendsto _).comp hpq)
      (p1pq_wk_of_tendsto ((c3.tendsto _).comp hpq)) m3.symm
  · intro N hN
    obtain ⟨ε, hε, hb⟩ := p1hl_hg_ball o hN
    refine ⟨{x | ‖x.1.1.1 - o.1.1.1‖ < ε ∧ ‖x.1.1.2 - o.1.1.2‖ < ε ∧ ‖x.1.2 - o.1.2‖ < ε},
      (isOpen_lt (c1.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt (c2.sub continuous_const).norm continuous_const).inter
          (isOpen_lt (c3.sub continuous_const).norm continuous_const)), by simpa using hε,
      fun l p hpV hp => ?_⟩
    obtain ⟨k, hkε, hk⟩ := p1pq_param_lim (l := l) (x := fun n => (p n).1.1.1) (c := o.1.1.1)
      (ε := ε) fun n => by rw [dist_eq_norm]; exact (hpV n).1.le
    obtain ⟨a, haε, ha⟩ := p1pq_param_lim (l := l) (x := fun n => (p n).1.1.2) (c := o.1.1.2)
      (ε := ε) fun n => by rw [dist_eq_norm]; exact (hpV n).2.1.le
    obtain ⟨w, hwε, hv⟩ := p1hl_wk_ball (p1hl_WL_ntEu C l) fun n => (hpV n).2.2.le
    rw [dist_eq_norm] at haε hkε
    obtain ⟨hw, q, hqN, rfl, rfl, hq⟩ := hb k a w hkε haε hwε
    exact ⟨q, hqN, p1hl_hg_lim hle hE h h1 (fun n => p1hl_hg_ne hle hE h _ (hp n)) hw hk
      (((continuous_apply p1nbJ).tendsto _).comp ha) hv hq⟩
  · have hd := (p1ohThin_T hβ C (isOpen_ball (x := D.κ₀) (ε := D.t)) D.κ₀ D.r D.s).dense
    have hd' := hd.preimage (f := fun x : OO => (ULift.up.{1} x))
      Homeomorph.ulift.symm.isOpenMap
    exact closure_mono (fun q hq => (p1hg_dom C hle hE hβ h q).2 fun e =>
      (show ∀ i, q.1.1.2 i ≠ 0 from hq) p1nbJ (congrFun e p1nbJ)) (hd' o)

/-- The same for the object map of the uniformizer `p1hgUnif`. -/
theorem p1hl_hg_map (h1 : ∀ j, (ntA2 C).s0 j = 1) : P1hlChart (p1hgMap C hle hE hβ h) := fun z =>
  P1hlAt.comp_openEmbedding (f := ULift.down) Homeomorph.ulift.isOpenEmbedding
    (p1hl_hg hle hE h h1 z.down)

end Chart

end GWMemoir
