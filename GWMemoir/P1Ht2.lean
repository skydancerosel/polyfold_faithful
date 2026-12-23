import GWMemoir.P1Ht1
import GWMemoir.P1Ho3
import GWMemoir.P1OrjL1

/-!
# Superposition terms of order zero over `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164) and §4.3 (pp. 83–84), for genus `0`, `Q = ℙ¹ = S²`.

Let `u : S² → S²` be smooth and `N(y, x, w)` a map with values in the linear maps from `ℝ³` to a
finite dimensional space `E''`, smooth at all `y, x ∈ S²`, `w ∈ ℝ³`.  A section `η` of `u*TS²`
gives the `1`-form `y ↦ N(y, u(y), Tι η(y)) ∘ Tι_y` with values in `E''`.

* `p1htF N u η`: this form;
* `p1ht_exists_coef`: coefficients on the discs of an atlas for a map which is smooth for all values
  of the section, without a condition on their size;
* `p1ht_exists_incForm`: the form `y ↦ Tι_y` has smooth blocks;
* **`p1ht_exists_sup`**: there is a map `s` from the blocks of the sections of `u*TS²` to the blocks
  of the forms with values in `E''` which represents `η ↦ p1htF N u η`, and which on every level is
  `C^∞` into the next level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Coefficients which are smooth for all values of the section -/

section Coef

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {u : sphere3.S → S2} {A : SectionAtlas (E := E2) sphere3 u}

/-- **Coefficients from maps which are smooth over a neighbourhood of the closed disc.** -/
theorem p1ht_exists_coef {f : Fin A.nd → (ℝ × ℝ) × E2 → E' →L[ℝ] E''} {O : Fin A.nd → Set (ℝ × ℝ)}
    (hO : ∀ i, IsOpen (O i)) (hK : ∀ i, closedDisc ⊆ O i)
    (hf : ∀ i, ∀ p ∈ O i, ∀ c, ContDiffAt ℝ ∞ (f i) (p, c)) :
    ∃ g : P1hsCoef A 1 (Module.finrank ℝ E'') (Module.finrank ℝ E'),
      ∀ i, ∀ p ∈ closedDisc, ∀ (c : E2) k l, g.g i k l (p1bvCoord p (fun _ => 1) c) =
        crd k (f i (p, c) (Module.finBasis ℝ E' l)) := by
  have hex : ∀ i, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, x ∉ O i → χ =ᶠ[𝓝 x] 0) ∧
      ∀ x ∈ closedDisc, χ x = 1 := by
    intro i
    obtain ⟨χ, h0', h1', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × ℝ)
      (n := ⊤) (hO i).isClosed_compl isCompact_closedDisc.isClosed
      (disjoint_compl_left_iff_subset.2 (hK i))
    exact ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, fun x hx =>
      Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) h0', fun x hx => h1'.self_of_nhdsSet x hx⟩
  choose χ hχ hχ0 hχ1 using hex
  have hsm : ∀ i k l, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E2 =>
      χ i q.1 * crd k (f i q (Module.finBasis ℝ E' l)) := by
    intro i k l
    rw [contDiff_iff_contDiffAt]
    rintro ⟨p, c⟩
    by_cases hp : p ∈ O i
    · exact ((hχ i).comp contDiff_fst).contDiffAt.mul
        ((contDiff_crd k).contDiffAt.comp (p, c) ((hf i p hp c).clm_apply contDiffAt_const))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h' : ∀ᶠ x in 𝓝 p, χ i x = 0 := hχ0 i p hp
      have h : ∀ᶠ q : (ℝ × ℝ) × E2 in 𝓝 (p, c), χ i q.1 = 0 :=
        (continuous_fst.tendsto (p, c)).eventually h'
      filter_upwards [h] with q hq
      rw [hq, zero_mul]
  let π : P1BvArg 1 → (ℝ × ℝ) × E2 := fun q => (q.1, q.2.2)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hl : ContDiff ℝ ∞ fun q : P1BvArg 1 => q.2.1 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_fst.comp contDiff_snd)
  refine ⟨⟨fun i k l q => (p1bvConv 1 q).2.1 0 * (χ i (π (p1bvConv 1 q)).1 *
      crd k (f i (π (p1bvConv 1 q)) (Module.finBasis ℝ E' l))),
    fun i k l => (hl.mul ((hsm i k l).comp hπ)).comp contDiff_p1bvConv, fun i k l => ?_⟩,
    fun i p hp c k l => ?_⟩
  · rw [p1bvConv_zero]
    exact zero_mul _
  · change (p1bvConv 1 (p1bvCoord p (fun _ => 1) c)).2.1 0 *
      (χ i (π (p1bvConv 1 (p1bvCoord p (fun _ => 1) c))).1 *
        crd k (f i (π (p1bvConv 1 (p1bvCoord p (fun _ => 1) c))) (Module.finBasis ℝ E' l))) = _
    rw [p1bvConv_coord hp]
    change 1 * (χ i p * crd k (f i (p, c) (Module.finBasis ℝ E' l))) = _
    rw [hχ1 i p hp, one_mul, one_mul]

end Coef

/-! ## 2. The form `Tι` -/

section Inc

variable {u : sphere3.S → S2} (A : SectionAtlas (E := E2) sphere3 u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The disc representatives of `y ↦ Tι_y` are smooth. -/
lemma p1ht_inc_rep (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E3)) :
    formDiscRep (p1nsCst E3 A) i d k (fun y : S2 => incD y) = fun p => discCut p *
      crd k (fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1)) := by
  funext p
  refine congrArg (fun r => discCut p * crd k r) ?_
  refine (p1bt8_formAt_const (X := sphere3) (u := fun _ : sphere3.S => (0 : E3)) (fun _ => rfl)
    (A.center i) (fun y : S2 => incD y) _ _).trans ?_
  exact (congrArg (fun T : E2 →L[ℝ] E3 => T (EuclideanSpace.single d 1))
    (fderiv_s2Inc (A.center i) (sphere3.place (A.center i) (A.ε i) p))).symm

lemma p1ht_inc_smooth (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E3)) :
    ContDiff ℝ ∞ (fun p => discCut p *
      crd k (fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1))) :=
  contDiff_discCut.mul ((contDiff_crd k).comp
    ((((contDiff_s2Inc _).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_place (X := sphere3) _ _)).clm_apply contDiff_const))

/-- **The form `y ↦ Tι_y` has smooth blocks.** -/
theorem p1ht_exists_incForm : ∃ w ∈ (fibreBlocks (p1nsCst E3 A) δ h0 hmono).smooth,
    IsFormRep (A := p1nsCst E3 A) (fun y : S2 => incD y) w := by
  have hs : ∀ (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E3)),
      tsupport (fun p => discCut p *
        crd k (fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p)
          (EuclideanSpace.single d 1))) ⊆ KP := fun i d k =>
    (tsupport_mul_subset_left.trans tsupport_discCut).trans closedDisc_sub_KP
  let W : ∀ n, (fibreBlocks (p1nsCst E3 A) δ h0 hmono) n := fun n =>
    ((fun o => toHK (p1ht_inc_smooth A o.1 o.2.1 o.2.2) (hs o.1 o.2.1 o.2.2) (2 + n)
      (Neck.δ_nonneg δ h0 hmono n)), 0)
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨W 0, (ScScale.mem_smooth_iff _).2 fun n => ⟨W n, ?_⟩, fun i d k => ?_,
    fun j => (hnn.false j).elim⟩
  · refine Prod.ext (funext fun o => ?_) (funext fun jk => (hnn.false jk.1).elim)
    apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine (val_fibre_toBase (A := p1nsCst E3 A) n _ o).trans (Lp.ext ?_)
    exact (val_toHK (p1ht_inc_smooth A o.1 o.2.1 o.2.2) (hs o.1 o.2.1 o.2.2) (2 + n)
      (Neck.δ_nonneg δ h0 hmono n)).trans (val_toHK (p1ht_inc_smooth A o.1 o.2.1 o.2.2)
        (hs o.1 o.2.1 o.2.2) 2 (Neck.δ_nonneg δ h0 hmono 0)).symm
  · rw [p1ht_inc_rep]
    exact val_toHK (p1ht_inc_smooth A i d k) (hs i d k) 2 (Neck.δ_nonneg δ h0 hmono 0)

end Inc

/-! ## 3. The superposition -/

section Sup

variable {E'' : Type} [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']

/-- **The form `y ↦ N(y, u(y), Tι η(y)) ∘ Tι_y`.** -/
def p1htF (N : E3 × E3 × E3 → E3 →L[ℝ] E'') (u : S2 → S2) (η : Section E2 sphere3) :
    Form E'' sphere3 :=
  fun y : S2 => (N ((y : E3), (u y : E3), incD (u y) (η y))).comp (incD y)

/-- Smooth at all points of `S² × S² × ℝ³`. -/
def P1htSm (N : E3 × E3 × E3 → E3 →L[ℝ] E'') : Prop :=
  ∀ (y x : S2) (w : E3), ContDiffAt ℝ ∞ N ((y : E3), (x : E3), w)

variable {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

variable (u) in
/-- The arguments `(y, u(y), Tι η(y))` in the disc `(z, ε)`, in terms of the reading of `η`. -/
def p1htArg (z : S2) (ε : ℝ) (q : (ℝ × ℝ) × E2) : E3 × E3 × E3 :=
  (s2Inc z (sphere3.place z ε q.1),
    s2Inc (u z) (S2DegLin.s2U u z (sphere3.place z ε q.1)),
    fderiv ℝ (s2Inc (u z)) (S2DegLin.s2U u z (sphere3.place z ε q.1)) q.2)

include hu in
lemma p1htArg_smooth {z : S2} {ε : ℝ} {q : (ℝ × ℝ) × E2}
    (hq : sphere3.place z ε q.1 ∈ S2DegLin.s2UDom u z) : ContDiffAt ℝ ∞ (p1htArg u z ε) q := by
  have hp : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × E2 => sphere3.place z ε q.1) q :=
    ((contDiff_place (X := sphere3) z ε).comp contDiff_fst).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × E2 => S2DegLin.s2U u z (sphere3.place z ε q.1)) q :=
    ContDiffAt.comp (g := S2DegLin.s2U u z) q ((S2DegLin.contDiffOn_s2U hu z).contDiffAt
      ((S2DegLin.isOpen_s2UDom hu.continuous z).mem_nhds hq)) hp
  exact ((contDiff_s2Inc z).contDiffAt.comp q hp).prodMk
    (((contDiff_s2Inc (u z)).contDiffAt.comp q h1).prodMk
      ((((contDiff_s2Inc (u z)).fderiv_right (m := ∞) (by simp)).contDiffAt.comp q h1).clm_apply
        contDiffAt_snd))

/-- The arguments are points of `S² × S² × ℝ³`. -/
lemma p1htArg_mem (z : S2) (ε : ℝ) (q : (ℝ × ℝ) × E2) : ∃ (y x : S2) (w : E3),
    p1htArg u z ε q = ((y : E3), (x : E3), w) :=
  ⟨_, _, _, rfl⟩

lemma p1htArg_pt {z : S2} {ε : ℝ} {p : ℝ × ℝ} (η : Section E2 sphere3)
    (hq : sphere3.place z ε p ∈ S2DegLin.s2UDom u z) :
    p1htArg u z ε (p, S2DegLin.s2C u z η (sphere3.place z ε p)) =
      (((p1bt9y z ε p : S2) : E3), ((u (p1bt9y z ε p) : S2) : E3),
        incD (u (p1bt9y z ε p)) (η (p1bt9y z ε p))) := by
  have hx : u (p1bt9y z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hq
  refine Prod.ext rfl (Prod.ext ?_ (p1ns_incD_chart (u z) (u (p1bt9y z ε p)) hx _).symm)
  change (((extChartAt 𝓘(ℝ, E2) (u z)).symm (extChartAt 𝓘(ℝ, E2) (u z) (u (p1bt9y z ε p))) : S2) :
    E3) = _
  rw [(extChartAt 𝓘(ℝ, E2) (u z)).left_inv hx]

include hu hA in
/-- **The superposition is of order zero.** -/
theorem p1ht_exists_sup {N : E3 × E3 × E3 → E3 →L[ℝ] E''} (hN : P1htSm N) :
    ∃ s : (blocks A δ h0 hmono) 0 → (fibreBlocks (p1nsCst E'' A) δ h0 hmono) 0,
      P1hoLvl (E := blocks A δ h0 hmono) (F := fibreBlocks (p1nsCst E'' A) δ h0 hmono) univ s ∧
      ∀ (η : Section E2 sphere3) (v : (blocks A δ h0 hmono) 0), IsRep η v →
        IsFormRep (A := p1nsCst E'' A) (p1htF N u η) (s v) := by
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨g, hg⟩ := p1ht_exists_coef (A := A)
    (f := fun i q => N (p1htArg u (A.center i) (A.ε i) q))
    (O := fun i => (fun p => sphere3.place (A.center i) (A.ε i) p) ⁻¹' S2DegLin.s2UDom u (A.center i))
    (fun i => (S2DegLin.isOpen_s2UDom hu.continuous _).preimage
      (contDiff_place (X := sphere3) _ _).continuous)
    (fun i p hp => S2DegLin.place_mem_s2UDom hA i (closedDisc_sub_KP hp))
    (fun i p hp c => by
      obtain ⟨y, x, w, h⟩ := p1htArg_mem (u := u) (A.center i) (A.ε i) (p, c)
      have h1 := hN y x w
      rw [← h] at h1
      exact ContDiffAt.comp (g := N) (p, c) h1 (p1htArg_smooth hu hp))
  obtain ⟨w, hw, hwr⟩ := p1ht_exists_incForm A δ h0 hmono
  refine ⟨_, p1ho_lvl_mul g hu hA G δ h0 hmono (fun _ => 1) hw, fun η v hr => ?_⟩
  have h := p1hs_coef_rep (g := g) (hu := hu) (hA := hA) (G := G) hr (fun _ => 1)
    (L := fun y : S2 => N ((y : E3), (u y : E3), incD (u y) (η y))) (fun i p hp k l => by
      refine (hg i p hp _ k l).trans ?_
      exact congrArg (fun r => crd k (N r (Module.finBasis ℝ E3 l)))
        (p1htArg_pt η (S2DegLin.place_mem_s2UDom hA i (closedDisc_sub_KP hp))))
    hwr
  have e := p1hsC_clm_apply g hu hA G δ h0 hmono (fun _ => 1, v) w
  exact (congrArg (IsFormRep (A := p1nsCst E'' A) (p1htF N u η)) e).mp h

end Sup

end GWMemoir
