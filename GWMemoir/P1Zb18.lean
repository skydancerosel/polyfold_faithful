import GWMemoir.P1Zb17
import GWMemoir.P1Ori43

/-!
# The orientation of `∂̄_J` which is complex at all glued maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101); read through the 2021 book, Definitions 6.6.16 and 12.5.4.

On the model of a covering family let `T_z` be the evaluations of the stable maps at the points of
the sphere and `J` the structures `ζ ↦ -ζ ∘ j` on the fibres.

* `P1zbNat o`: the orientation `o` of `∂̄_J` is complex at every smooth glued map, that is, it is
  the complex orientation for the structure with `dT_z(J v) = T_z × dT_z v` on the tangent space and
  `ζ ↦ -ζ ∘ j` on the fibre;
* `p1zbNat_unique`: there is at most one such orientation, since the nodal maps are thin;
* **`p1zbNat_exists`**: there is one, and it satisfies the conditions of `P1OriModel`: it is
  invariant under the morphisms and it is the complex one at the maps `(p, 0)` of the smooth chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

universe u

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B} {f : Obj → W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  {j : V → V → V} {T : S → Obj → V}
  {JKx : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K}

/-- **Complex structures over `R` from evaluations**, as `p1ol_extend_cxStr`, with the evaluation
property at all points of `R`. -/
theorem p1zb_extend_ev {R S₀ : Set Obj} (hR : IsOpen R)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (𝒥 : P1ohCxStr E f S₀)
    (hT : ∀ (z : S) (τ : Mor), X.src τ ∈ R → X.tgt τ ∈ R → T z (X.tgt τ) = T z (X.src τ))
    (hJK : ∀ x hs, x ∈ S₀ → 𝒥.JK x hs = JKx x hs)
    (hK2 : ∀ x hs, x ∈ R → ∀ k, JKx x hs (JKx x hs k) = -k)
    (hKm : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R →
      x' ∈ R → ∀ k, E.morKx σ hx hx' hs hs' (JKx x hs k) = JKx x' hs' (E.morKx σ hx hx' hs hs' k))
    (h𝒥 : ∀ x hs, x ∈ S₀ → P1olIsEv (B := B) j T x hs (𝒥.JT x hs))
    (hA : ∀ x, x ∈ R → x ∉ S₀ → x ∈ X.PObj.smoothSet → Nonempty (P1olAt (f := f) j T JKx x)) :
    ∃ 𝒦 : P1ohCxStr E f R, (∀ x hs, x ∈ S₀ → 𝒦.JT x hs = 𝒥.JT x hs) ∧ 𝒦.JK = JKx ∧
      (∀ x, x ∈ R → x ∉ S₀ → x ∈ X.PObj.smoothSet → P1olLoc 𝒦 x) ∧
      ∀ x hs, x ∈ R → P1olIsEv (B := B) j T x hs (𝒦.JT x hs) := by
  classical
  let JT : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T :=
    fun x hs => if hx : x ∈ R ∧ x ∉ S₀ then ((hA x hx.1 hx.2 hs).some.exists_J hs hf hsec).choose
      else 𝒥.JT x hs
  have hJT : ∀ x hs (hx : x ∈ R) (hx' : x ∉ S₀),
      JT x hs = ((hA x hx hx' hs).some.exists_J hs hf hsec).choose := fun x hs hx hx' =>
    dif_pos ⟨hx, hx'⟩
  have hJT' : ∀ x hs, x ∈ S₀ → JT x hs = 𝒥.JT x hs := fun x hs hx => dif_neg fun h => h.2 hx
  have hJ : ∀ x hs, x ∈ R → P1olIsEv (B := B) j T x hs (JT x hs) := fun x hs hx => by
    by_cases hx' : x ∈ S₀
    · rw [hJT' x hs hx']; exact h𝒥 x hs hx'
    · have A := (hA x hx hx' hs).some
      rw [hJT x hs hx hx']
      exact ⟨fun z => ⟨_, A.ev_orPt A.mem hs (mem_ball_self A.ρ_pos) z⟩,
        fun w w' h => A.sep A.mem hs (mem_ball_self A.ρ_pos) h,
        ((hA x hx hx' hs).some.exists_J hs hf hsec).choose_spec.1⟩
  refine ⟨⟨JT, JKx, fun x hs hx => ?_, hK2, fun x hs hx => ?_, ?_, hKm⟩, hJT', rfl, ?_, hJ⟩
  · by_cases hx' : x ∈ S₀
    · rw [hJT' x hs hx']; exact 𝒥.JT_sq x hs hx'
    · rw [hJT x hs hx hx']; exact ((hA x hx hx' hs).some.exists_J hs hf hsec).choose_spec.2.1
  · by_cases hx' : x ∈ S₀
    · rw [hJT' x hs hx', ← hJK x hs hx']; exact 𝒥.lin x hs hx'
    · obtain ⟨L, hL, hLJ⟩ := ((hA x hx hx' hs).some.exists_J hs hf hsec).choose_spec.2.2
      refine ⟨L, hL, ?_⟩
      rw [hJT x hs hx hx']
      exact p1oh_scPlus_of_cx (orPt B x hs) hs (hK2 x hs hx) hLJ
  · intro σ x x' hx hx' hs hs' hxR hxR' v
    refine (hJ x' hs' hxR').sep _ _ fun z L hL => ?_
    obtain ⟨L₀, hL₀⟩ := (hJ x hs hxR).ex z
    have k := p1olEv_mor E hR (hT z) σ hx hx' hs hs' hxR hxR' hL₀ hL
    rw [(hJ x' hs' hxR').isJ z L hL, k, k, (hJ x hs hxR).isJ z _ hL₀]
    congr 1
    have := hT z σ (hx ▸ hxR) (hx' ▸ hxR')
    rw [hx, hx'] at this
    exact this.symm
  · intro x hx hx' hs
    have A := (hA x hx hx' hs).some
    exact ⟨A.c, A.hc, A.ρ, A.D, A.mem, A.ρ_pos, fun y hy hsy hb hyR =>
      A.read hy hsy hb (hJ y hsy hyR).isJ⟩

/-- The complex orientation for structures over `R` with the evaluation property and the structure
`J` on the fibres. -/
theorem p1zb_cx_of_str {R : Set Obj} (𝒦 : P1ohCxStr E f R) (hf : B.IsScFredholmSection f)
    {J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})} (hK : 𝒦.JK = p1ohJKg B J) {x : Obj} (hx : x ∈ R)
    (hs : x ∈ X.PObj.smoothSet) (hE : P1olIsEv (B := B) j T x hs (𝒦.JT x hs)) {o : Orx f hf x hs}
    (h : ∃ D ∈ (orPt B x hs).linSet f, ∀ v, D (𝒦.JT x hs v) = 𝒦.JK x hs (D v))
    (ho : o = p1ohOr (orPt B x hs) hf (𝒦.JT_sq x hs hx) (𝒦.JK_sq x hs hx) h) :
    P1zbCx hf j T J x hs o := by
  obtain ⟨JT, JK, a, b, c, d, e⟩ := 𝒦
  dsimp only at hK
  subst hK
  exact ⟨JT x hs, ⟨hE.ex, hE.sep, hE.isJ⟩, a x hs hx, b x hs hx, h, ho⟩

end Ep

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (J : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
  (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v))

local notation "MX" => p1ohMX D In h322 N hT
local notation "CR" => p1gb_crProps D In h322 hT (p1gbAll_chartCR N) k' δ'
local notation "FF" => dbarFunctor (p1gbFb D In h322 hT) (p1gb_proposition_3_39 D In h322 hT)
  (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
  (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT)
local notation "RR" => p1ohR D In h322 N hT
local notation "SM" => p1okSm D In h322 N hT
local notation "FT" => p1ori_fredholmTame D In h322 N hT k' δ'
local notation "LM" => p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT) (FT)
local notation "OT" => p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  D.hδs D.rSm_le_reg
local notation "OBu" => p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d

/-- **`o` satisfies the conditions of `P1OriModel`.** -/
def P1zbWit (o : P1Ori7Or D In h322 N hT k' δ') : Prop :=
  haveI := paracompactSpace_rn_prod (MX).X.PObj
  haveI := paracompactSpace_rn_pullback (MX).B
  IsSectionOrientation (FF) (FT).toIsScFredholmSection o ∧
    (MX).E.IsOrInvariant (dbarFunctor_mem_fredholm (CR))
      (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough o ∧
    ∃ osm : ∀ y (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
        Orx (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
          (OT).toIsScFredholmSection y hy,
      (∀ p, osm (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
          (p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) =
        p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p) ∧
      ∀ x (hx : x ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj))
          (hs : x ∈ (MX).X.PObj.smoothSet),
        o x hs = (p1oriL D In h322 N hT).orxVia (FT).toIsScFredholmSection
          (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
          (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough
          hx hs (osm ((p1oriL D In h322 N hT).ϕ x)
            (((p1oriL D In h322 N hT).mem_smoothSet_iff hx).1 hs))

theorem p1zbWit_model : P1OriModel D In h322 N hT k' δ' ↔
    ∃ o, P1zbWit D In h322 N hT k' δ' o := Iff.rfl

/-- The structures `J_i(x)` on the fibres of the model. -/
abbrev p1zbJX : ∀ x : (MX).Obj, ((MX).P ⁻¹' {x}) →L[ℝ] ((MX).P ⁻¹' {x}) :=
  p1ohJW (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322) (p1g2SZ D In h322)
    (p1gb_memS D In h322) hT.choose_spec.1 J

/-- **The orientation `o` is complex at every smooth glued map.** -/
def P1zbNat (o : P1Ori7Or D In h322 N hT k' δ') : Prop :=
  haveI := paracompactSpace_rn_prod (MX).X.PObj
  haveI := paracompactSpace_rn_pullback (MX).B
  P1onIsSectionOr (FT) o ∧ ∀ (x : (MX).Obj) (hs : x ∈ (MX).X.PObj.smoothSet), x ∈ RR →
    P1zbCx (B := (MX).B) (FT).toIsScFredholmSection (fun w v => crossL w v)
      (p1olT D In h322 N hT) (p1zbJX D In h322 N hT J) x hs (o x hs)

/-- **There is at most one orientation which is complex at the glued maps.** -/
theorem p1zbNat_unique {o o' : P1Ori7Or D In h322 N hT k' δ'}
    (h : P1zbNat D In h322 N hT k' δ' J o) (h' : P1zbNat D In h322 N hT k' δ' J o') : o = o' :=
  p1zb_or_eq_of_thin (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT) (FT)
    (p1oh_thin D In h322 N hT) h.1 h'.1 fun x hx hs => (h.2 x hs hx).unique (h'.2 x hs hx)

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- **The orientation which is complex at the glued maps exists**, and it satisfies the conditions
of `P1OriModel`. -/
theorem p1zbNat_exists (hM : P1ohMorK D In h322 N hT J) (hA : P1olEvLoc D In h322 N hT k' δ' J)
    (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v)) :
    ∃ o, P1zbNat D In h322 N hT k' δ' J o ∧ P1zbWit D In h322 N hT k' δ' o := by
  have := paracompactSpace_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_pullback (MX).B
  have := paracompactSpace_rn_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_rn_pullback (MX).B
  have hX := p1ori_isTame D In h322 N hT
  have hb := p1ori_bump D In h322 N hT
  have hft := FT
  have hR := p1oh_thin D In h322 N hT
  have hcl := p1ok_isClopen_sm D In h322 N hT
  obtain ⟨𝒦, h1, h2, h3, h4⟩ := p1zb_extend_ev (E := (MX).E) (f := FF)
    (j := fun w v => crossL w v) (T := p1olT D In h322 N hT) (JKx := p1ohJK D In h322 N hT J)
    hR.isOpen (FT).toIsScFredholmSection hb.hasScPlusSectionsThrough
    (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ)
    (fun z τ _ _ => p1olT_mor D In h322 N hT z τ) (fun _ _ _ => rfl) (fun x hs _ => hM.1 x hs)
    (fun σ _ _ hx hx' hs hs' _ _ k => hM.2 σ hx hx' hs hs' k)
    (p1ol_evSm D In h322 N hT k' δ' J hJ) hA
  obtain ⟨oR, hv, hc, hinv⟩ := p1ol_family_gen (dbarFunctor_mem_fredholm (CR))
    hb.hasScPlusSectionsThrough (LM) hR.isOpen 𝒦 fun x hx hs => by
      by_cases hS : x ∈ SM
      · refine ⟨SM, hS, p1okOc D In h322 N hT k' δ', p1okOc_cont D In h322 N hT k' δ',
          fun y hyS hyR hys h => ?_⟩
        have hex := p1ok_ex_cx (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) y hys hyS
        refine (p1okOc_cx D In h322 N hT k' δ' J hJ y hyS hys hex).trans ?_
        exact p1ol_or_congr _ _ (h1 y hys hyS).symm (by rw [h2]; rfl) _ _ _ _ _ h
      · exact p1ol_contG _ hX hb hft 𝒦 hs (h3 x hx hS hs)
  obtain ⟨o, ho, hoR⟩ := p1oh_extend (LM) hR (p1on_twoPointed hb hft) hc
  have hsec := (p1on_isSectionOr_iff hX hb hft o).2 ho
  refine ⟨o, ⟨hsec, fun x hs hx => ?_⟩, hsec, ?_, p1okOsm D, fun p => p1okOsm_mz D p _, ?_⟩
  · exact p1zb_cx_of_str 𝒦 _ h2 hx hs (h4 x hs hx) (p1ok_ex_cx 𝒦 x hs hx)
      ((hoR x hx hs).trans (hv x hx hs (p1ok_ex_cx 𝒦 x hs hx)))
  · refine p1oh_isOrInvariant (MX).E (dbarFunctor_mem_fredholm (CR)) hb.hasScPlusSectionsThrough
      hX hb hft ho hR fun φ x x' hx hx' hs hs' hxR hx'R => ?_
    exact (congrArg _ (hoR x hxR hs)).trans
      ((hinv φ hx hx' hs hs' hxR hx'R).trans (hoR x' hx'R hs').symm)
  · intro x hx hs
    have hxR := p1oh_sm_subset D In h322 N hT hx
    have hex := p1ok_ex_cx (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) x hs hx
    refine ((hoR x hxR hs).trans (hv x hxR hs (p1ok_ex_cx 𝒦 x hs hxR))).trans ?_
    refine (p1ol_or_congr _ _ (h1 x hs hx) (by rw [h2]; rfl) _ _
      ((p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ).JT_sq x hs hx)
      ((p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ).JK_sq x hs hx) _ hex).trans ?_
    exact (p1okOc_cx D In h322 N hT k' δ' J hJ x hx hs hex).symm.trans (dif_pos hx)

end Model

p1ord_translate GWMemoir.p1zbNat_exists GWMemoir.p1zbNat_unique GWMemoir.p1zbWit_model

end GWMemoir
