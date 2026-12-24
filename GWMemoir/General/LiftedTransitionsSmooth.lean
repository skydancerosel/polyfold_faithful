import GWMemoir.General.LiftedProposition339
import GWMemoir.General.LiftedFormSmoothness

/-!
# The transitions of the lifted families are sc-smooth on the fibres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, Proposition 3.39, pp. 95–98.
Let `q ↦ F(q) = (q, Φ_q, f(q))` be the germ of transitions between two good uniformizing families given by Theorem 3.13.

* `LiftedChart.IsSmoothTransitionGerm`: what is used of Theorem 3.13: `f` is sc-smooth, the isomorphisms `Φ_q⁻¹` are
  core-smooth in `q`, and smooth in the coordinates of the necks at the nodes (Appendix 5.1);
* `LiftedChart.fibreOp`: the map `ξ ↦ ξ'` on the whole space `F`, by means of the projection `ρ_a`;
* **`LiftedChart.IsSmoothTransitionGerm.smoothOnFibres`**: the solutions `ξ'(q, ξ)` are sc-smooth in `(q, ξ)` for
  the levels `(n, n)` and `(n, n + 1)`;
* `liftedTransitionsSmooth_of_germs`: the hypothesis of `lifted_proposition_3_39`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

open GoodData GoodData.UniformizingDomain

namespace LiftedChart

variable {A A' : LiftedChart om m δ J}

/-- The parameter `q` of the source of a transition. -/
abbrev srcPar (b : A.unif.Trans A'.unif) : A.D.params A.o A.hβ := par (show A.V.Space from b.src)

lemma srcPar_val {b : A.unif.Trans A'.unif} {q : A.V.Space} (h : b.src = q) : (srcPar b).1 = q.down.1 := by
  subst h; rfl

/-- The parameter `q'` of the target of a transition. -/
abbrev tgtPar (b : A.unif.Trans A'.unif) : A'.D.params A'.o A'.hβ := par (show A'.V.Space from b.tgt)

/-- The isomorphism `Φ⁻¹ : S'_{a'} → S_a` of a transition. -/
def invMap (b : A.unif.Trans A'.unif) :
    A'.D.𝒟.Glued (gl (tgtPar b)).toPlumbing → A.D.𝒟.Glued (gl (srcPar b)).toPlumbing := (transIso b).φ.symm.φ

/-- **The regularity of the germ `q ↦ F(q) = (q, Φ_q, f(q))` of Theorem 3.13**: on an open set `N` which contains the
source of `h`, the map `f` is the restriction of an sc-smooth map; the maps `Φ_q⁻¹` have smooth lifts in finitely many
sc-smooth parameters `θ(q)` near the points which are not nodal; and they are smooth families in the coordinates of the
necks near the nodal points `x'` with `a'_{x'} = 0`. -/
def IsSmoothTransitionGerm (h : A.unif.Trans A'.unif) (F : A.V.Space → A.unif.Trans A'.unif) : Prop :=
  ∃ N : Set (A.D.ParSp 0), IsOpen N ∧ (show A.V.Space from h.src).down.1 ∈ N ∧
    (∀ q : A.V.Space, q.down.1 ∈ N → (F q).src = q) ∧
    (∃ f : A.D.ParSp 0 → A'.D.ParSp 0, IsScSmooth N f ∧ ∀ q : A.V.Space, q.down.1 ∈ N → (tgtPar (F q)).1 = f q.down.1) ∧
    (∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
      (θ : A.D.ParSp 0 → P), IsScSmooth (F := ScBanach.const P) N θ ∧ ∀ q : A.V.Space, q.down.1 ∈ N →
        SmoothLiftsAt A'.D.𝒟 A.D.𝒟 (fun q : A.V.Space => θ q.down.1) (fun q => (gl (tgtPar (F q))).toPlumbing)
          (fun q => (gl (srcPar (F q))).toPlumbing) (fun q => invMap (F q)) q) ∧
    ∀ q : A.V.Space, q.down.1 ∈ N → ∀ x', (gl (tgtPar (F q))).toPlumbing.at' x' = 0 →
      ∃ x, IsNeckGerm N (fun q : A.V.Space => q.down.1) (fun q => srcPar (F q)) (fun q => tgtPar (F q))
        (fun q => invMap (F q)) q x' x

/-! ## 1. The operators on the space `F` -/

/-- The projection `ρ_a` onto the fibre over `q`. -/
def fibreProj (A : LiftedChart om m δ J) (q : A.V.Space) : A.D.Fu J 0 →L[ℝ] hatFibre J (par q) 0 :=
  ((A.V.formFam J).P q.down.1.1 0).codRestrict (hatFibre J (par q) 0) fun w =>
    (formFam_apply_iff q _).1 ((A.V.formFam J).idem _ ((A.V.bundleBase J).rad _ (p1bg_mem_O_U _ q.down.2)) w)

lemma fibreProj_val (q : A.V.Space) (w : A.D.Fu J 0) : (A.fibreProj q w).1 = (A.V.formFam J).P q.down.1.1 0 w := rfl

lemma fibreProj_of_mem {q : A.V.Space} {w : A.D.Fu J 0} (hw : w ∈ hatFibre J (par q) 0) :
    A.fibreProj q w = ⟨w, hw⟩ := Subtype.ext ((formFam_apply_iff q w).2 hw)

/-- **The map `ξ ↦ ξ'(q, ρ_a ξ)`** of a transition. -/
def fibreOp (b : A.unif.Trans A'.unif) : A.D.Fu J 0 →L[ℝ] A'.D.Fu J 0 :=
  (hatFibre J (tgtPar b) 0).subtypeL.comp
    ((GoodData.fibreMap A.hT A'.hT A.short A'.short (transIso b) :
      hatFibre J (srcPar b) 0 →L[ℝ] hatFibre J (tgtPar b) 0).comp (A.fibreProj b.src))

lemma fibreOp_mem (b : A.unif.Trans A'.unif) (w : A.D.Fu J 0) : fibreOp b w ∈ hatFibre J (tgtPar b) 0 :=
  Subtype.mem _

lemma pullbackForm_fibreOp (b : A.unif.Trans A'.unif) (w : A.D.Fu J 0) :
    (transIso b).φ.pullbackForm (liftForm A'.hT (tgtPar b) (fibreOp b w)) =
      liftForm A.hT (srcPar b) ((A.V.formFam J).P (srcPar b).1.1 0 w) :=
  pullbackForm_fibreMap A.hT A'.hT A.short A'.short (transIso b) (A.fibreProj b.src w)

/-! ## 2. The sc-smoothness -/

open Classical in
/-- The retraction onto the parameters. -/
def toSpace (A : LiftedChart om m δ J) (y : A.D.ParSp 0) : A.V.Space :=
  if h : y ∈ (A.V.bundleBase J).r.U then ULift.up ⟨(A.V.bundleBase J).r y, p1bg_r_mem_O _ h⟩
  else ULift.up ⟨0, A.V.zero_mem_dom⟩

lemma toSpace_val {y : A.D.ParSp 0} (h : y ∈ (A.V.bundleBase J).r.U) :
    (A.toSpace y).down.1 = (A.V.bundleBase J).r y := by rw [toSpace, dif_pos h]

lemma toSpace_self (q : A.V.Space) : A.toSpace q.down.1 = q :=
  ULift.ext _ _ (Subtype.ext ((toSpace_val (p1bg_mem_O_U _ q.down.2)).trans (p1bg_r_eq_self _ q.down.2)))

lemma continuousAt_toSpace {y : A.D.ParSp 0} (h : y ∈ (A.V.bundleBase J).r.U) : ContinuousAt A.toSpace y := by
  have h1 : ContinuousAt (A.V.bundleBase J).r y :=
    (continuousOn_of_isScSmooth (A.V.bundleBase J).r.isScSmooth).continuousAt ((A.V.bundleBase J).isOpen.mem_nhds h)
  have h2 : ContinuousAt (fun y => (A.toSpace y).down.1) y := h1.congr
    (Filter.eventually_of_mem ((A.V.bundleBase J).isOpen.mem_nhds h) fun z hz => (toSpace_val hz).symm)
  have h3 : ContinuousAt (fun y => (A.toSpace y).down) y := Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2
  exact Homeomorph.ulift.symm.continuous.continuousAt.comp h3

/-- **Proposition 3.39, the solutions `ξ'(q, ξ)` are sc-smooth** for the levels `(n, n)` and `(n, n + 1)`. -/
theorem IsSmoothTransitionGerm.smoothOnFibres {h : A.unif.Trans A'.unif} {F : A.V.Space → A.unif.Trans A'.unif}
    (hF : IsSmoothTransitionGerm h F) : SmoothOnFibres h F := by
  obtain ⟨N, hN, hhN, hsrc, ⟨f, hf, hfe⟩, ⟨P, i1, i2, i3, θ, hθ, hlift⟩, hneck⟩ := hF
  set DB := A.V.bundleBase J with hDB
  let G : Set (A.D.ParSp 0) := DB.r.U ∩ DB.r ⁻¹' N
  have hG : IsOpen G := (continuousOn_of_isScSmooth DB.r.isScSmooth).isOpen_inter_preimage DB.isOpen hN
  have hGr : ∀ y ∈ G, (A.toSpace y).down.1 = DB.r y := fun y hy => toSpace_val hy.1
  have hGN : ∀ y ∈ G, (A.toSpace y).down.1 ∈ N := fun y hy => by rw [hGr y hy]; exact hy.2
  have hGs : ∀ y ∈ G, (F (A.toSpace y)).src = A.toSpace y := fun y hy => hsrc _ (hGN y hy)
  have hrs : IsScSmooth G fun y => (A.toSpace y).down.1 :=
    IsScSmooth.congr (isScDomain_open hG) (fun y hy => (hGr y hy).symm)
      (IsScSmooth.of_subset (isScDomain_open hG) inter_subset_left DB.r.isScSmooth)
  have hP1 : ∀ y ∈ G, (srcPar (F (A.toSpace y))).1 = (A.toSpace y).down.1 := fun y hy =>
    srcPar_val (hGs y hy)
  have hPa : ∀ y ∈ G, (srcPar (F (A.toSpace y))).1.1 = y.1 := fun y hy => by
    rw [hP1 y hy, hGr y hy]; exact DB.fst y hy.1
  let T : A.D.ParSp 0 → A.D.Fu J 0 →L[ℝ] A'.D.Fu J 0 := fun y => fibreOp (F (A.toSpace y))
  -- the statement for the levels `(n, n)` and `(n, n + 1)` at once
  have key : ∀ {Y : ScBanach} {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} (_ : 2 ≤ k) (_ : k ≤ 3)
      (S : Y 0 →L[ℝ] A.D.Fu J 0),
      IsScForms A.D.A ε e0 emono k (Y := A.D.ParSp.prod Y) (G ×ˢ univ)
        (fun z => A.D.formOf J ((A.V.formFam J).P (srcPar (F (A.toSpace z.1))).1.1 0 (S z.2))) →
      IsScForms A'.D.A ε e0 emono k (Y := A.D.ParSp.prod Y) (G ×ˢ univ)
        (fun z => A'.D.formOf J (T z.1 (S z.2))) := by
    intro Y k ε e0 emono hk2 hk3 S hw
    have hO : IsOpen (G ×ˢ (univ : Set (Y 0))) := hG.prod isOpen_univ
    have hd : IsScDomain (A.D.ParSp.prod Y) (G ×ˢ univ) := isScDomain_open (X := A.D.ParSp.prod Y) hO
    have hfst : IsScSmooth (E := A.D.ParSp.prod Y) (F := A.D.ParSp) (G ×ˢ univ) fun z => (A.toSpace z.1).down.1 :=
      IsScSmooth.comp hd (isScDomain_open hG) hrs ((A.D.ParSp.prodFstOp Y).isScSmooth hd) fun z hz => hz.1
    have hcont : ∀ z ∈ G ×ˢ (univ : Set (Y 0)), ContinuousAt (fun z : (A.D.ParSp.prod Y) 0 => A.toSpace z.1) z :=
      fun z hz => ContinuousAt.comp (g := A.toSpace) (f := fun z : A.D.ParSp 0 × Y 0 => z.1)
        (continuousAt_toSpace hz.1.1) continuousAt_fst
    refine isScForms_transition (X := A.D.ParSp.prod Y) hO (q := fun z => srcPar (F (A.toSpace z.1)))
      (q' := fun z => tgtPar (F (A.toSpace z.1))) (IsScSmooth.congr hd (fun z hz => (hP1 z.1 hz.1).symm) hfst)
      (IsScSmooth.congr hd (fun z hz => (hfe _ (hGN z.1 hz.1)).symm)
        (IsScSmooth.comp hd (isScDomain_open hN) hf hfst fun z hz => hGN z.1 hz.1))
      hk2 hk3 A.hT A'.hT A.short A'.short (g := fun z => invMap (F (A.toSpace z.1)))
      (θ := fun z => θ (A.toSpace z.1).down.1)
      (IsScSmooth.comp hd (isScDomain_open hN) hθ hfst fun z hz => hGN z.1 hz.1)
      (fun z hz => SmoothLiftsAt.comp_map (ρ := fun z : (A.D.ParSp.prod Y) 0 => A.toSpace z.1)
        (hlift _ (hGN z.1 hz.1)) (hcont z hz)) (fun z hz x' hx' => ?_)
      (w := fun z => (A.V.formFam J).P (srcPar (F (A.toSpace z.1))).1.1 0 (S z.2))
      (w' := fun z => T z.1 (S z.2)) (fun z _ => fibreOp_mem _ _)
      (fun z _ => ⟨transIso (F (A.toSpace z.1)), fun _ => rfl, pullbackForm_fibreOp _ _⟩) hw
    obtain ⟨x, hx⟩ := hneck _ (hGN z.1 hz.1) x' hx'
    exact ⟨x, IsNeckGerm.comp (ρ := fun z : (A.D.ParSp.prod Y) 0 => A.toSpace z.1) hx hN hO (hcont z hz) hfst
      fun z hz => hGN z.1 hz.1⟩
  have hrad : ∀ y ∈ G, ‖y.1‖ < (A.V.formFam J).r := fun y hy => DB.rad y hy.1
  refine ⟨G, T, hG, ?_, p1BvFib_of_blocks A'.D.centre hG ?_ ?_, fun q hq he => ?_⟩
  · have hO := (show A.V.Space from h.src).down.2
    exact ⟨p1bg_mem_O_U DB hO, by rw [mem_preimage, p1bg_r_eq_self DB hO]; exact hhN⟩
  · refine key (Y := A.D.Fu J) le_rfl (by norm_num) (ContinuousLinearMap.id ℝ _) ?_
    have hd : IsScDomain (A.D.ParSp.prod (A.D.Fu J)) (G ×ˢ univ) := P1BvFib.dom hG
    refine isScForms_form A.D.centre hd (IsScSmooth.congr hd (fun z hz => ?_)
      (IsScSmooth.comp hd isScDomain_parU (A.V.formFam J).smooth ((p1bgForget _ (A.D.Fu J)).isScSmooth hd)
        fun z hz => hrad z.1 hz.1))
    change (A.V.formFam J).P z.1.1 0 z.2 = (A.V.formFam J).P (srcPar (F (A.toSpace z.1))).1.1 0 z.2
    rw [hPa z.1 hz.1]
  · refine key (Y := (A.D.Fu J).shift) (by norm_num) le_rfl ((A.D.Fu J).toBase 1) ?_
    have hd : IsScDomain (A.D.ParSp.prod (A.D.Fu J).shift) (G ×ˢ univ) := P1BvFib.dom hG
    have h1 := isScForms_form_one A.D.centre hd
      (IsScSmooth.comp hd isScDomain_parU (p1f_smooth_one (A.V.formFam J))
        ((p1bgForget _ (A.D.Fu J).shift).isScSmooth hd) fun z hz => hrad z.1 hz.1)
    have e : ∀ z ∈ G ×ˢ (univ : Set ((A.D.Fu J).shift 0)),
        A.D.formOf J ((A.D.Fu J).toBase 1 ((A.V.formFam J).P z.1.1 1 z.2)) =
          A.D.formOf J ((A.V.formFam J).P (srcPar (F (A.toSpace z.1))).1.1 0 ((A.D.Fu J).toBase 1 z.2)) :=
      fun z hz => by
        rw [hPa z.1 hz.1]
        exact congrArg (A.D.formOf J) (((A.V.formFam J).P z.1.1).toBase_comm 1 z.2)
    exact ⟨fun i => (h1.disc i).congr fun z hz => congrArg (discBlock A.D.A i) (e z hz),
      fun x => (h1.neck x).congr fun z hz => congrArg (neckBlock A.D.A x) (e z hz)⟩
  · have hT : T (show A.V.Space from (F q).src).down.1 = fibreOp (F q) := by
      change fibreOp (F (A.toSpace (show A.V.Space from (F q).src).down.1)) = _
      rw [toSpace_self, he]
    intro w hw
    rw [hT]
    refine ⟨fibreOp_mem _ _, (pullbackForm_fibreOp _ _).trans ?_⟩
    exact congrArg _ ((formFam_apply_iff (F q).src w).2 hw)

end LiftedChart

open LiftedChart

/-- **The hypothesis of `lifted_proposition_3_39`** follows from the regularity of the transition germs of
Theorem 3.13. -/
theorem liftedTransitionsSmooth_of_germs (TD : (goodUniformizers om m δ).TransitionData) {κ : Type}
    (A : κ → LiftedChart om m δ J)
    (h : ∀ (i j : κ) (b : (A i).unif.Trans (A j).unif),
      IsSmoothTransitionGerm b (TD.map (liftedUnif A i) (liftedUnif A j) b)) : LiftedTransitionsSmooth TD A :=
  fun i j b => (h i j b).smoothOnFibres

end GWMemoir.General
