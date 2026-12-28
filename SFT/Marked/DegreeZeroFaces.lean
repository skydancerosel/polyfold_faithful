import SFT.Marked.MarkedSigns
import SFT.Marked.StokesPoints
import SFT.Marked.DegreeZeroForms
import SFT.Marked.RepeatedOrbits
import SFT.Marked.Coefficients
import SFT.Marked.FaceCount

/-!
# The identity of the faces for words of degree zero

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.3.

Let `w` be a word of closed forms of degree `0`. Then `Ω_w` is a function of the values at the marked points, and the integrals `c(a, w)` are sums over the solutions with `ind D = 1`.

* `wordValue Θ w α`: the value of `Ω_w` at a building `α`; `DecoWeight.signed`: the signed count times the sign of the word of the ends, which does not depend on the decoration if the ends are good;
* **`ConsistentPerturbation.classIntegrals_c_zero`**: `c(a, w)` is the sum over the solutions `α` in the class `a` of `1/#Aut α` times the signed count times `Ω_w(α)`;
* **`ConsistentPerturbation.sum_boundary_zero`**: the sum of these terms over the boundary points of the solutions with `ind D = 2` in a class is zero;
* `ConsistentPerturbation.pairSum_eq`: the contribution of the buildings which are joined from two given curves;
* **`ConsistentPerturbation.faceIdentity_degree_zero`**: the equation of `ClassIntegrals.FaceIdentity` for the words of degree `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building
open ConsistentPerturbation (branchSum boundaryClasses)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- A closed form of degree `m = 0` as a form of degree `0`. -/
theorem exists_zeroForm {A : EP.{1}} {m : ℕ} (hm : m = 0) (η : ↥(A.X.epForms m)) (hη : A.epFormsInftyD m (A.epFormsInftyOf m 0 η) = 0) :
    ∃ η' : A.epFormsInfty 0, A.epFormsInftyD 0 η' = 0 ∧ ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet → A.zeroFormEval η' (A.X.PObj.levelVal 1 x) = η.1 x fun _ => 0 := by
  subst hm
  exact ⟨_, hη, fun x hx => A.zeroFormEval_levelVal η hx⟩

/-! ## 1. The values at the buildings -/

section Values

variable {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i))

/-- **The value of `Ω_w`**, for a word of degree `0`, at a building. -/
def wordValue (w : List τ) (α : Building H 3 (δ.δ 0).δ) : ℝ := multValue (zeroPartOf Θ) w α.markMultiset

theorem wordValue_iso (w : List τ) {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : wordValue Θ w α = wordValue Θ w β := by rw [wordValue, wordValue, f.markMultiset_eq]

variable {par : orbits H → ZMod 2} {bp : orbits H → Q} (hN : H.IsNondegenerate) (C : DecoWeight δ par bp)

/-- The signed count times the sign of the word of the ends. -/
def _root_.SFT.Building.DecoWeight.signed (α : Building H 3 (δ.δ 0).δ) (d : Deco bp α) : ℚ := C.σ α d * ClassIntegrals.endSign (vars hN par) (goodWord α d.N) (goodWord α d.P)

theorem _root_.SFT.Building.DecoWeight.signed_eq {α : Building H 3 (δ.δ 0).δ} (hα : EndsGood α) (d d' : Deco bp α) : C.signed hN α d' = C.signed hN α d := by
  classical
  have h1 := C.smul_word_indep hN hα d d'
  have hNp : d'.N.Perm d.N := (List.perm_ext_iff_of_nodup d'.nodupN d.nodupN).2 fun x => (d'.memN x).trans (d.memN x).symm
  have hPp : d'.P.Perm d.P := (List.perm_ext_iff_of_nodup d'.nodupP d.nodupP).2 fun x => (d'.memP x).trans (d.memP x).symm
  have h2 := congrArg (fun W : Weyl.W (vars hN par) => W.1 ⟨Weyl.cnt (goodWord α d.N), Weyl.cnt (goodWord α d.P), 0, 0⟩) h1
  have c1 : Weyl.cnt (goodWord α d'.N) = Weyl.cnt (goodWord α d.N) := Weyl.cnt_perm (hNp.filterMap _)
  have c2 : Weyl.cnt (goodWord α d'.P) = Weyl.cnt (goodWord α d.P) := Weyl.cnt_perm (hPp.filterMap _)
  unfold DecoWeight.signed ClassIntegrals.endSign
  rw [c1, c2]
  exact h2

theorem _root_.SFT.Building.DecoWeight.signed_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (d : Deco bp α) : C.signed hN β (d.map f) = C.signed hN α d := by
  have h1 := Deco.Along.map f d
  rw [DecoWeight.signed, DecoWeight.signed, C.iso f d (d.map f) h1.N h1.P h1.ray, goodWord_congr h1.orbits.1, goodWord_congr h1.orbits.2]

open Classical in
/-- The term of a building of the class `b`. -/
def faceValue (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (b : BClass H) (w : List τ) (α : Building H 3 (δ.δ 0).δ) : ℝ := if α.cls = b then (C.signed hN α (dec α) : ℝ) * wordValue Θ w α else 0

variable (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) {b : BClass H} (g1 : AllGood b.1.2.2.1) (g2 : AllGood b.1.2.2.2) (w : List τ)
include g1 g2

theorem faceValue_eq {α : Building H 3 (δ.δ 0).δ} (hα : α.cls = b) (d : Deco bp α) : faceValue Θ hN C dec b w α = (C.signed hN α d : ℝ) * wordValue Θ w α := by
  rw [faceValue, if_pos hα, C.signed_eq hN ((endsGood_iff d).2 (by rw [hα]; exact ⟨g1, g2⟩)) d]

theorem faceValue_iso (α β : Building H 3 (δ.δ 0).δ) (hf : Nonempty (Iso α β)) : faceValue Θ hN C dec b w α = faceValue Θ hN C dec b w β := by
  obtain ⟨f⟩ := hf
  have h1 : β.cls = α.cls := cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  by_cases hα : α.cls = b
  · rw [faceValue_eq Θ hN C dec g1 g2 w hα (dec α), faceValue_eq Θ hN C dec g1 g2 w (h1.trans hα) ((dec α).map f), C.signed_iso, wordValue_iso Θ w f]
  · rw [faceValue, faceValue, if_neg hα, if_neg (h1 ▸ hα)]

end Values

variable [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

namespace ConsistentPerturbation

/-! ## 2. The integrals as sums over the solutions -/

variable {hn hR 𝔉} in
/-- The value at a solution with `ind D = 1`. -/
theorem bldValue_zero {α : Building H 3 (δ.δ 0).δ} {LN LP : List (OrbitsStar H)} {o : PtOrientation R hn hR} (h1 : IsOrOver (indexClassPart R 𝒰 α.cls ((0 : ℕ) : ℤ)) o) (h2 : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 α.cls ((0 : ℕ) : ℤ)) LN LP o) (hr : IsPoint R 𝒰 Λ α)
    {w : List τ} (hw : wordDeg d w = 0) (e : Deco 𝔉.basePoint α) (hN' : e.N.map α.data.orbit = LN) (hP' : e.P.map α.data.orbit = LP) :
    bldValue Λ o ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩ α = (h.markedCount hn hR 𝔉 α e : ℝ) * wordValue Θ w α := by
  obtain ⟨x, hx⟩ := h.over.exists_level_obj hn hR hr.1
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (class_bld T))
  have hys := smooth_of_solution h hR (isTameFredholm_rep hn hR).1 hr.1 hx
  have hd := Deco.Along.map f e
  have h3 : repOr hn hR 𝔉 x T (e.map f) hys = o _ hys := h2 T T.mem (h.over.mem_zeroPart hn hR hr.1 hr.2 hx) hys (e.map f).num ⟨hd.orbits.1.trans hN', hd.orbits.2.trans hP'⟩
  have h4 : branchSum R Λ (signOf (repOr hn hR 𝔉) x T (e.map f)) = branchSum R Λ (ptSign o x) := Finset.sum_congr rfl fun L hL => congrArg (_ * ·) <| by
    rw [(h.signOf_point (hr.iso f) hys (e.map f) hL).1, h3, ptSign, dif_pos hys]
  rw [h.markedCount_eq hn hR 𝔉 (Or.inl hr) hd, h4, h.over.bldValue_eq h1 _ hr.1 hr.2 hx, ptValue]
  exact congrArg _ (evalForm_zero Θ R hw hx)

variable (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)

/-- The decorations whose words of the ends are the lists `L`, for the buildings with good ends. -/
def IsAdapted {bp : orbits H → Q} (D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco bp z.out) : Prop := ∀ z : Cl H 3 (δ.δ 0).δ, EndsGood z.out → goodWord z.out (D z).N = L z.out.cls.1.2.2.1 ∧ goodWord z.out (D z).P = L z.out.cls.1.2.2.2

include hL in
theorem exists_isAdapted {bp : orbits H → Q} (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : ∃ D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco bp z.out, IsAdapted L D := by
  classical
  have key : ∀ z : Cl H 3 (δ.δ 0).δ, ∃ d : Deco bp z.out, EndsGood z.out → goodWord z.out d.N = L z.out.cls.1.2.2.1 ∧ goodWord z.out d.P = L z.out.cls.1.2.2.2 := fun z => by
    by_cases hz : EndsGood z.out
    · obtain ⟨g1, g2⟩ := (endsGood_iff (dec z.out)).1 hz
      obtain ⟨d', h1, h2⟩ := exists_deco_words (dec z.out) (hL _ g1) (hL _ g2)
      exact ⟨d', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨dec z.out, fun h1 => absurd h1 hz⟩
  choose D hD using key
  exact ⟨D, hD⟩

theorem IsAdapted.orbits {L} {bp : orbits H → Q} {D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco bp z.out} (hD : IsAdapted L D) {z : Cl H 3 (δ.δ 0).δ} (hz : EndsGood z.out) :
    (D z).N.map z.out.data.orbit = (L z.out.cls.1.2.2.1).map (fun g => some g.1) ∧ (D z).P.map z.out.data.orbit = (L z.out.cls.1.2.2.2).map fun g => some g.1 := by
  rw [map_orbit_goodWord (mem_goodEnds hz (D z)).2, map_orbit_goodWord (mem_goodEnds hz (D z)).1, (hD z hz).1, (hD z hz).2]
  exact ⟨rfl, rfl⟩

/-- **The integral over a class for a word of degree `0`** is the sum over the solutions with `ind D = 1` in the class of `1/#Aut` times the signed count times the value of `Ω_w`. -/
theorem classIntegrals_c_zero {a : BClass H} (ha : a.IsConn) (gN : GoodEnds 𝔉.orbPar a.1.2.2.1) (gP : GoodEnds 𝔉.orbPar a.1.2.2.2) {w : List τ} (hw : wordDeg d w = 0) {D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco 𝔉.basePoint z.out} (hD : IsAdapted L D) :
    (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a w = ∑ z ∈ (h.over.finite_oneSolutions hn hR a).toFinset, (wt z.out : ℝ) * ((h.markedCount hn hR 𝔉 z.out (D z) : ℝ) * wordValue Θ w z.out) := by
  obtain ⟨o, h1, h2⟩ := h.over.exists_orientation_lists hn hR 𝔉 a (wordDeg d w : ℤ) gN gP ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1)
  have h1' := h1
  have h2' := @h2
  rw [hw] at h1' h2'
  refine (h.classValue_eq hn hR 𝔉 ⟨ha, gN, gP, (hL _ gN.1).symm, (hL _ gP.1).symm⟩ h1 h2 _).trans ?_
  refine (dif_neg (by omega) : h.over.partValue h1 _ = zeroSum 𝒰 Λ a o _).trans ((finsum_mem_eq_finite_toFinset_sum _ (h.over.finite_oneSolutions hn hR a)).trans (Finset.sum_congr rfl fun z hz => ?_))
  obtain ⟨rfl, hz'⟩ := (h.over.finite_oneSolutions hn hR _).mem_toFinset.1 hz
  obtain ⟨o1, o2⟩ := hD.orbits ((endsGood_iff (D z)).2 ⟨gN.1, gP.1⟩)
  rw [h.bldValue_zero Θ hΘ h1' h2' hz' hw (D z) o1 o2]

/-! ## 3. The boundary points -/

include hΘ in
/-- `Ω_w` as a closed form of degree `0`. -/
theorem exists_closedForm (R : CRRep δ) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) {w : List τ} (hw : wordDeg d w = 0) :
    ∃ η' : R.S.A.baseEP.epFormsInfty 0, R.S.A.baseEP.epFormsInftyD 0 η' = 0 ∧ ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → R.S.A.baseEP.zeroFormEval η' (R.S.A.X.PObj.levelVal 1 x) = evalForm R Θ w x fun _ => 0 := by
  have h1 := exists_zeroForm (A := R.S.A.baseEP) hw ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩ (epFormsInftyD_evalClass_eq_zero (R := R) Θ hΘ hcl w)
  exact h1

/-- The values of `Ω_w` at the objects, from the values at the buildings. -/
theorem wordForm_values (R : CRRep δ) {w : List τ} (hw : wordDeg d w = 0) {W : R.S.A.Obj → ℝ} (h4 : ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → W (R.S.A.X.PObj.levelVal 1 x) = evalForm R Θ w x fun _ => 0)
    (x : R.S.A.X.PObj.Level 1) (α : Building H 3 (δ.δ 0).δ) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : W (R.S.A.X.PObj.levelVal 1 x) = wordValue Θ w α :=
  (h4 x hs).trans (evalForm_zero Θ R hw hx)

/-- The signed count at a boundary point, for the orientation which belongs to the lists of the ends. -/
theorem markedCount_endPoint {b : BClass H} {LN LP : List (OrbitsStar H)} {o : PtOrientation R hn hR} (h2 : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 b 1) LN LP o) {α : Building H 3 (δ.δ 0).δ} (hz : IsEndPoint R 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1}
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hm : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 b 1) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (e : Deco 𝔉.basePoint α) (hN' : e.N.map α.data.orbit = LN) (hP' : e.P.map α.data.orbit = LP) :
    h.markedCount hn hR 𝔉 α e = branchSum R Λ (outSign (isTameFredholm_rep hn hR).1.2 hys (o _ hys)) := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (class_bld T))
  have hd := Deco.Along.map f e
  have h5 : repOr hn hR 𝔉 x T (e.map f) hys = o _ hys := h2 T T.mem hm hys (e.map f).num ⟨hd.orbits.1.trans hN', hd.orbits.2.trans hP'⟩
  rw [h.markedCount_eq hn hR 𝔉 (Or.inr hz) hd]
  exact Finset.sum_congr rfl fun L hL => congrArg (_ * ·) <| by rw [(h.signOf_endPoint (hz.iso f) hys (e.map f) hL).1, h5]

include hΘ in
/-- **The boundary points of the solutions with `ind D = 2` in a class, counted with signs and with the values of `Ω_w`, have the sum zero**, for a word `w` of degree `0` and closed forms. -/
theorem sum_boundary_zero (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) {b : BClass H} (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) {w : List τ} (hw : wordDeg d w = 0) {LN LP : List (OrbitsStar H)} {D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco 𝔉.basePoint z.out}
    (hD : ∀ z : Cl H 3 (δ.δ 0).δ, z.out.cls = b → (D z).N.map z.out.data.orbit = LN ∧ (D z).P.map z.out.data.orbit = LP) :
    ∑ᶠ z ∈ boundaryClasses R 𝒰 Λ b, (wt z.out : ℝ) * ((h.markedCount hn hR 𝔉 z.out (D z) : ℝ) * wordValue Θ w z.out) = 0 := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨o, h1, h2⟩ := h.over.exists_orientation_lists hn hR 𝔉 b 1 eN eP LN LP
  obtain ⟨η, h3, h4⟩ := exists_closedForm Θ hΘ R hcl hw
  replace h4 := wordForm_values Θ R hw h4
  choose X hX using fun z : boundaryClasses R 𝒰 Λ b => h.over.exists_level_obj hn hR z.2.2.1
  have hys := fun z : boundaryClasses R 𝒰 Λ b => smooth_of_solution h hR hF z.2.2.1 (hX z)
  rw [← finsum_set_coe_eq_finsum_mem (f := fun z => (wt z.out : ℝ) * ((h.markedCount hn hR 𝔉 z.out (D z) : ℝ) * wordValue Θ w z.out)), ← h.sum_outSign_form_eq_zero hR h1 η h3 X hX hys]
  refine finsum_congr fun z => ?_
  have e1 := h.markedCount_endPoint hn hR 𝔉 h2 (α := z.1.out) z.2.2 (hX z) (h.mem_of_boundaryClasses hR hF hft z.2 (hX z)).2.1 (hys z) (D z.1) (hD z.1 z.2.1).1 (hD z.1 z.2.1).2
  have e2 := h4 (X z) z.1.out (hys z) (hX z)
  exact congrArg₂ (fun (q : ℚ) (r : ℝ) => (wt z.1.out : ℝ) * ((q : ℝ) * r)) e1 e2.symm

include h hn hR in
/-- **A boundary point is joined from two connected solutions with `ind D = 1`.** -/
theorem exists_isJoin_of_isEndPoint {α : Building H 3 (δ.δ 0).δ} (hα : IsEndPoint R 𝒰 Λ α) : ∃ x : Cl H 3 (δ.δ 0).δ × Cl H 3 (δ.δ 0).δ, IsPoint R 𝒰 Λ x.1.out ∧ IsPoint R 𝒰 Λ x.2.out ∧ IsJoin le_rfl (δ.δ 0).pos x.1.out x.2.out α := by
  obtain ⟨h1, h2, h3⟩ := hα
  obtain ⟨v, u, hj, hv, hu, hv1, hu1⟩ := (h.of_ind_two hR (isTameFredholm_rep hn hR).1 h1 h2).2 h3
  obtain ⟨-, hs, p, q, hp, hq, hall, ⟨f⟩, ⟨g⟩⟩ := hj
  obtain ⟨fv⟩ := toCl_eq_iff.1 (toCl_out v.toCl).symm
  obtain ⟨fu⟩ := toCl_eq_iff.1 (toCl_out u.toCl).symm
  exact ⟨(v.toCl, u.toCl), IsPoint.iso ⟨hv, hv1⟩ fv, IsPoint.iso ⟨hu, hu1⟩ fu, h3, hs, p, q, hp, hq, hall, ⟨f.trans fv⟩, ⟨g.trans fu⟩⟩

theorem _root_.SFT.Building.IsJoin.isConn {v u α : Building H 3 (δ.δ 0).δ} (hj : IsJoin le_rfl (δ.δ 0).pos v u α) : v.cls.IsConn ∧ u.cls.IsConn := by
  obtain ⟨-, -, p, q, -, -, -, ⟨f⟩, ⟨g⟩⟩ := hj
  exact ⟨(isConn_iso f).2 (cls_pieceBuilding_isConn p), (isConn_iso g).2 (cls_pieceBuilding_isConn q)⟩

/-! ## 4. The buildings joined from two curves -/

variable {b : BClass H}

/-- The contribution of the buildings of the class `b` which are joined from `v` and `u`. -/
def pairSum (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (b : BClass H) (w : List τ) (v u : Building H 3 (δ.δ 0).δ) : ℝ :=
  open Classical in ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls.IsConn}, wt z.out • (if z.out.cls = b then faceValue Θ hN (h.markedWeight hn hR 𝔉) dec b w z.out else 0)

/-- The product rule for the values. -/
theorem isProductAt_faceValue (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (g1 : AllGood b.1.2.2.1) (g2 : AllGood b.1.2.2.2) (w : List τ) {v u : Building H 3 (δ.δ 0).δ} (rv : IsPoint R 𝒰 Λ v) (ru : IsPoint R 𝒰 Λ u) (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn)
    (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u) :
    Building.IsProductAt (par := 𝔉.orbPar) hN hv hu dv du b (faceValue Θ hN (h.markedWeight hn hR 𝔉) dec b w)
      (-(h.markedCount hn hR 𝔉 v dv : ℝ) * ∑ S : Finset (Fin w.length), wordValue Θ (Weyl.restrictWord w S) v * wordValue Θ (Weyl.restrictWord w Sᶜ) u) (fun d' => (h.markedCount hn hR 𝔉 u d' : ℝ)) := by
  intro M _ hb
  obtain ⟨e, e1, e2, e3⟩ := h.markedCount_join hn hR 𝔉 hv hu cv cu rv ru M dv (RigidCount.fitTo dv du M) (RigidCount.fits_fitTo dv du M)
  have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
  rw [faceValue_eq Θ hN _ dec g1 g2 w hb e, DecoWeight.signed, geomSign, h4 e.N, h4 e.P, e1, e2, List.filterMap_append, List.filterMap_append, ← h4, ← h4, ← h4, ← h4, show wordValue Θ w (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = _ from multValue_join (zeroPartOf Θ) w hv hu M]
  change ((h.markedCount hn hR 𝔉 _ e * _ : ℚ) : ℝ) * _ = _
  rw [e3]
  push_cast
  simp only [wordValue]
  ring

theorem isRotated_markedCount (v : Building H 3 (δ.δ 0).δ) {u : Building H 3 (δ.δ 0).δ} (du : Deco 𝔉.basePoint u) : IsRotated (𝕜 := ℝ) v du fun d' => (h.markedCount hn hR 𝔉 u d' : ℝ) := fun p _ j => by
  change (((h.markedWeight hn hR 𝔉).σ u _ : ℚ) : ℝ) = _
  rw [(h.markedWeight hn hR 𝔉).σ_fitDeco du p j, Rat.cast_mul]
  rfl

theorem sum_two_factors {κ : Type*} [Fintype κ] (F a c a' c' : ℝ) (f g : κ → ℝ) : F * (a * (-c * ∑ S, f S * g S)) * (a' * c') = -F * ∑ S, (a * (c * f S)) * (a' * (c' * g S)) := by
  have h1 : ∑ S, (a * (c * f S)) * (a' * (c' * g S)) = a * c * a' * c' * ∑ S, f S * g S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1]; ring

/-- **Two curves with good ends** and decorations with the lists `L`: the contribution is the sum over the matchings of the positions of the ends, times the contributions of the two curves. -/
theorem pairSum_eq (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (g1 : AllGood b.1.2.2.1) (g2 : AllGood b.1.2.2.2) (w : List τ) {D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco 𝔉.basePoint z.out} (hD : IsAdapted L D) {v u : Cl H 3 (δ.δ 0).δ}
    (rv : IsPoint R 𝒰 Λ v.out) (ru : IsPoint R 𝒰 Λ u.out) (cv : v.out.cls.IsConn) (cu : u.out.cls.IsConn) (ev : EndsGood v.out) (eu : EndsGood u.out) :
    open Classical in pairSum h hn hR 𝔉 Θ hN dec b w v.out u.out =
      -((∑ M : Weyl.PMatch ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LP v.out.cls) ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LN u.out.cls) with M.dom.Nonempty ∧ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).joinCls v.out.cls u.out.cls M = b,
          (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).faceWeight v.out.cls u.out.cls M : ℚ) : ℝ) *
        ∑ S : Finset (Fin w.length), ((wt v.out : ℝ) * ((h.markedCount hn hR 𝔉 v.out (D v) : ℝ) * wordValue Θ (Weyl.restrictWord w S) v.out)) * ((wt u.out : ℝ) * ((h.markedCount hn hR 𝔉 u.out (D u) : ℝ) * wordValue Θ (Weyl.restrictWord w Sᶜ) u.out)) := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hv := (h.of_ind_one hR hF rv.1 rv.2).1
  have hu := (h.of_ind_one hR hF ru.1 ru.2).1
  have h1 := sum_join_faceWeight (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ) hv hu cv cu ev eu (D v) (D u) (hD v ev).1 (hD v ev).2 (hD u eu).1 (hD u eu).2 b (faceValue_iso Θ hN (h.markedWeight hn hR 𝔉) dec g1 g2 w)
    (h.isProductAt_faceValue hn hR 𝔉 Θ hN dec g1 g2 w rv ru hv hu cv cu (D v) (D u)) (h.isRotated_markedCount hn hR 𝔉 v.out (D u))
  refine Eq.trans ?_ (h1.trans ?_)
  · unfold pairSum; congr!
  · exact sum_two_factors _ _ _ _ _ _ _

/-- **A bad end**: the contribution is zero. -/
theorem pairSum_eq_zero (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (g1 : AllGood b.1.2.2.1) (g2 : AllGood b.1.2.2.2) (w : List τ) {v u : Building H 3 (δ.δ 0).δ}
    (rv : IsPoint R 𝒰 Λ v) (ru : IsPoint R 𝒰 Λ u) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (hbad : ¬ (EndsGood v ∧ EndsGood u)) : pairSum h hn hR 𝔉 Θ hN dec b w v u = 0 := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hv := (h.of_ind_one hR hF rv.1 rv.2).1
  have hu := (h.of_ind_one hR hF ru.1 ru.2).1
  refine Eq.trans ?_ (sum_join_eq_zero hN hv hu cv cu hbad (dec v) (dec u) b g1 g2 (faceValue_iso Θ hN (h.markedWeight hn hR 𝔉) dec g1 g2 w) (h.isProductAt_faceValue hn hR 𝔉 Θ hN dec g1 g2 w rv ru hv hu cv cu (dec v) (dec u)) (h.isRotated_markedCount hn hR 𝔉 v (dec u)))
  unfold pairSum; congr!

/-- The contribution of two curves as a sum over the boundary points, for a function `X` which gives the two curves of a boundary point. -/
theorem pairSum_eq_sum (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (hb : b.IsConn) (w : List τ) (hfin : (boundaryClasses R 𝒰 Λ b).Finite) (X : Cl H 3 (δ.δ 0).δ → Cl H 3 (δ.δ 0).δ × Cl H 3 (δ.δ 0).δ)
    (hX : ∀ z ∈ boundaryClasses R 𝒰 Λ b, IsJoin le_rfl (δ.δ 0).pos (X z).1.out (X z).2.out z.out) {v u : Cl H 3 (δ.δ 0).δ} (rv : IsPoint R 𝒰 Λ v.out) (ru : IsPoint R 𝒰 Λ u.out) :
    open Classical in pairSum h hn hR 𝔉 Θ hN dec b w v.out u.out = ∑ z ∈ hfin.toFinset, if X z = (v, u) then (wt z.out : ℝ) * faceValue Θ hN (h.markedWeight hn hR 𝔉) dec b w z.out else 0 := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
  unfold pairSum
  refine finsum_congr fun z => ?_
  rw [finsum_eq_if, finsum_eq_if, Rat.smul_def]
  by_cases hz : z ∈ boundaryClasses R 𝒰 Λ b
  · rw [if_pos hz, if_pos hz.1]
    refine if_congr ⟨?_, fun e => ?_⟩ rfl rfl
    · rintro ⟨α, rfl, hj, -⟩
      obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out α.toCl).symm
      obtain ⟨h3, h4⟩ := (hX _ hz).nonempty_iso (hj.iso f)
      have h5 := toCl_eq_iff.2 h3
      have h6 := toCl_eq_iff.2 h4
      rw [toCl_out, toCl_out] at h5 h6
      exact Prod.ext h5 h6
    · have h1 := hX z hz
      rw [e] at h1
      exact ⟨z.out, toCl_out z, h1, hz.1 ▸ hb⟩
  · rw [if_neg hz]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨α, rfl, hj, -⟩ := h1
      obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out α.toCl).symm
      have hj' := hj.iso f
      have h3 := (h.ind_two_isJoin_iff hR hF (indexAdditive hn hR hF) hj').2 ⟨rv, ru⟩
      exact hz ⟨h2, h3.1, h3.2, hj'.1⟩
    · exact mul_zero _
    · rfl

/-- The same for the classes `a`, `a'` of the two curves. -/
theorem pairSum_cls (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (g1 : AllGood b.1.2.2.1) (g2 : AllGood b.1.2.2.2) (w : List τ) {D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco 𝔉.basePoint z.out} (hD : IsAdapted L D) {v u : Cl H 3 (δ.δ 0).δ}
    (rv : IsPoint R 𝒰 Λ v.out) (ru : IsPoint R 𝒰 Λ u.out) {a a' : BClass H} (ha : v.out.cls = a) (ha' : u.out.cls = a') (cv : a.IsConn) (cu : a'.IsConn) (h1 : AllGood a.1.2.2.1) (h2 : AllGood a.1.2.2.2) (h3 : AllGood a'.1.2.2.1) (h4 : AllGood a'.1.2.2.2) :
    open Classical in pairSum h hn hR 𝔉 Θ hN dec b w v.out u.out =
      -((∑ M : Weyl.PMatch ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LP a) ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LN a') with M.dom.Nonempty ∧ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).joinCls a a' M = b,
          (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).faceWeight a a' M : ℚ) : ℝ) *
        ∑ S : Finset (Fin w.length), ((wt v.out : ℝ) * ((h.markedCount hn hR 𝔉 v.out (D v) : ℝ) * wordValue Θ (Weyl.restrictWord w S) v.out)) * ((wt u.out : ℝ) * ((h.markedCount hn hR 𝔉 u.out (D u) : ℝ) * wordValue Θ (Weyl.restrictWord w Sᶜ) u.out)) := by
  subst ha ha'
  exact h.pairSum_eq hn hR 𝔉 Θ hΘ L hL hN dec g1 g2 w hD rv ru cv cu ((endsGood_iff (D v)).2 ⟨h1, h2⟩) ((endsGood_iff (D u)).2 ⟨h3, h4⟩)

theorem pairSum_not_conn (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (w : List τ) {v u : Building H 3 (δ.δ 0).δ} (hc : ¬ (v.cls.IsConn ∧ u.cls.IsConn)) : pairSum h hn hR 𝔉 Θ hN dec b w v u = 0 := by
  unfold pairSum
  exact finsum_mem_eq_zero_of_forall_eq_zero fun z ⟨α, _, hj, _⟩ => absurd hj.isConn hc

/-! ## 5. The identity of the faces -/

theorem sign_degree_zero {w : List τ} (hw : wordDeg d w = 0) (S : Finset (Fin w.length)) : (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) = -1 := by
  have h0 : ∀ i : Fin w.length, d (w.get i) = 0 := fun i => List.sum_eq_zero_iff.1 (show (w.map d).sum = 0 from hw) _ (List.mem_map_of_mem (List.get_mem w i))
  have h1 : shuffleExp d w (Weyl.placeColour S) = 0 := by
    rw [Weyl.shuffleExp_eq_sum]
    simp only [List.get_eq_getElem] at h0
    simp [h0]
  rw [h1, wordDeg_restrictWord hw]
  norm_num

theorem c_eq_zero {a : BClass H} (ha : ¬ (a.IsConn ∧ GoodEnds 𝔉.orbPar a.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a.1.2.2.2)) (w : List τ) : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a w = 0 := by
  by_contra hv
  obtain ⟨h1, -⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ hv
  exact ha ⟨h1.conn, h1.goodN, h1.goodP⟩

open Classical in
/-- **The term of a pair of classes** is the sum of the contributions of the pairs of solutions in the two classes. -/
theorem faceTerm_eq_pairs (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (g1 : AllGood b.1.2.2.1) (g2 : AllGood b.1.2.2.2) {w : List τ} (hw : wordDeg d w = 0) (a a' : BClass H) :
    (∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LP a) ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LN a') with M.dom.Nonempty ∧ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).joinCls a a' M = b,
      (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).faceWeight a a' M : ℝ) *
        ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a (Weyl.restrictWord w S) * (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a' (Weyl.restrictWord w Sᶜ))) =
      ∑ x ∈ (h.over.finite_oneSolutions hn hR a).toFinset ×ˢ (h.over.finite_oneSolutions hn hR a').toFinset, pairSum h hn hR 𝔉 Θ hN dec b w x.1.out x.2.out := by
  obtain ⟨D, hD⟩ := exists_isAdapted L hL dec
  have mem : ∀ x ∈ (h.over.finite_oneSolutions hn hR a).toFinset ×ˢ (h.over.finite_oneSolutions hn hR a').toFinset, (x.1.out.cls = a ∧ IsPoint R 𝒰 Λ x.1.out) ∧ x.2.out.cls = a' ∧ IsPoint R 𝒰 Λ x.2.out := fun x hx =>
    ⟨(h.over.finite_oneSolutions hn hR a).mem_toFinset.1 (Finset.mem_product.1 hx).1, (h.over.finite_oneSolutions hn hR a').mem_toFinset.1 (Finset.mem_product.1 hx).2⟩
  by_cases hg : (a.IsConn ∧ GoodEnds 𝔉.orbPar a.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a.1.2.2.2) ∧ a'.IsConn ∧ GoodEnds 𝔉.orbPar a'.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a'.1.2.2.2
  · obtain ⟨⟨ca, gN, gP⟩, ca', gN', gP'⟩ := hg
    rw [Finset.sum_congr rfl fun x hx => h.pairSum_cls hn hR 𝔉 Θ hΘ L hL hN dec g1 g2 w hD (mem x hx).1.2 (mem x hx).2.2 (mem x hx).1.1 (mem x hx).2.1 ca ca' gN.1 gP.1 gN'.1 gP'.1, ← Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_product, h.classIntegrals_c_zero hn hR 𝔉 Θ hΘ L hL hN ca gN gP (wordDeg_restrictWord hw S) hD, h.classIntegrals_c_zero hn hR 𝔉 Θ hΘ L hL hN ca' gN' gP' (wordDeg_restrictWord hw Sᶜ) hD, Finset.sum_mul_sum, sign_degree_zero hw,
      Rat.cast_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun M _ => by ring
  · have h0 : ∀ S : Finset (Fin w.length), (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a (Weyl.restrictWord w S) * (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a' (Weyl.restrictWord w Sᶜ) = 0 := fun S => by
      rcases not_and_or.1 hg with h1 | h1
      · rw [h.c_eq_zero hn hR 𝔉 Θ hΘ L hL hN h1, zero_mul]
      · rw [h.c_eq_zero hn hR 𝔉 Θ hΘ L hL hN h1, mul_zero]
    refine Eq.trans (b := (0 : ℝ)) (Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun M _ => by rw [h0, mul_zero]) (Finset.sum_eq_zero fun x hx => ?_).symm
    obtain ⟨⟨e1, r1⟩, e2, r2⟩ := mem x hx
    by_cases hc : a.IsConn ∧ a'.IsConn
    swap
    · exact h.pairSum_not_conn hn hR 𝔉 Θ hN dec w (by rw [e1, e2]; exact hc)
    by_cases hA : (AllGood a.1.2.2.1 ∧ AllGood a.1.2.2.2) ∧ AllGood a'.1.2.2.1 ∧ AllGood a'.1.2.2.2
    · rw [h.pairSum_cls hn hR 𝔉 Θ hΘ L hL hN dec g1 g2 w hD r1 r2 e1 e2 hc.1 hc.2 hA.1.1 hA.1.2 hA.2.1 hA.2.2,
        ClassIntegrals.sum_faceWeight_eq_zero_of_not_goodEnds _ a a' b hA.1.1 hA.1.2 hA.2.1 hA.2.2 fun h1 => hg ⟨⟨hc.1, h1.1⟩, hc.2, h1.2⟩, Rat.cast_zero, neg_zero, zero_mul]
    · refine h.pairSum_eq_zero hn hR 𝔉 Θ hN dec g1 g2 w r1 r2 (e1 ▸ hc.1) (e2 ▸ hc.2) fun h1 => hA ?_
      rw [← e1, ← e2]
      exact ⟨(endsGood_iff (dec _)).1 h1.1, (endsGood_iff (dec _)).1 h1.2⟩

include L hL hΘ in
/-- The sum of the terms of the boundary points of the class `b` is zero. -/
theorem sum_faceValue (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) {w : List τ} (hw : wordDeg d w = 0)
    (hfin : (boundaryClasses R 𝒰 Λ b).Finite) : ∑ z ∈ hfin.toFinset, (wt z.out : ℝ) * faceValue Θ hN (h.markedWeight hn hR 𝔉) dec b w z.out = 0 := by
  obtain ⟨D, hD⟩ := exists_isAdapted L hL dec
  have hg : ∀ z : Cl H 3 (δ.δ 0).δ, z.out.cls = b → EndsGood z.out := fun z hz => (endsGood_iff (dec _)).2 (by rw [hz]; exact ⟨eN.1, eP.1⟩)
  have h1 := h.sum_boundary_zero hn hR 𝔉 Θ hΘ hcl eN eP hw (D := D) (LN := (L b.1.2.2.1).map fun g => some g.1) (LP := (L b.1.2.2.2).map fun g => some g.1) fun z hz => by
    have h2 := hD.orbits (hg z hz)
    rwa [hz] at h2
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1
  rw [← mul_zero (ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L b.1.2.2.1) (L b.1.2.2.2) : ℝ), ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := (hfin.mem_toFinset.1 hz).1
  have h2 := hD z (hg z hz)
  rw [hz] at h2
  rw [faceValue_eq Θ hN _ dec eN.1 eP.1 w hz (D z), DecoWeight.signed, h2.1, h2.2]
  change _ * (((h.markedCount hn hR 𝔉 _ _ * _ : ℚ) : ℝ) * _) = _
  push_cast
  ring

/-- **The identity of the faces for words of degree zero.** Let the forms `Θ_i` be closed, `b` a connected class whose ends are good, without a repeated odd orbit, and `w` a word with `deg w = 0`. Then the equation of `ClassIntegrals.FaceIdentity` holds for `b` and `w`. -/
theorem faceIdentity_degree_zero (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hb : b.IsConn) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) {w : List τ} (hw : wordDeg d w = 0) :
    open Classical in ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LP p.1) ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).LN p.2) with M.dom.Nonempty ∧ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).joinCls p.1 p.2 M = b,
      (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).faceWeight p.1 p.2 M : ℝ) *
        ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c p.1 (Weyl.restrictWord w S) * (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c p.2 (Weyl.restrictWord w Sᶜ)) = 0 := by
  classical
  let dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α := fun α => (nonempty_numDeco (bp := 𝔉.basePoint) le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint α).some.toDeco
  obtain ⟨o, ho, -⟩ := h.over.exists_orientation_lists hn hR 𝔉 b 1 eN eP [] []
  have hfin := h.finite_boundaryClasses hR ho
  have hex : ∀ z : Cl H 3 (δ.δ 0).δ, ∃ x : Cl H 3 (δ.δ 0).δ × Cl H 3 (δ.δ 0).δ, z ∈ boundaryClasses R 𝒰 Λ b → IsPoint R 𝒰 Λ x.1.out ∧ IsPoint R 𝒰 Λ x.2.out ∧ IsJoin le_rfl (δ.δ 0).pos x.1.out x.2.out z.out := fun z => by
    by_cases hz : z ∈ boundaryClasses R 𝒰 Λ b
    · obtain ⟨x, hx⟩ := h.exists_isJoin_of_isEndPoint hn hR hz.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨(z, z), fun h1 => absurd h1 hz⟩
  choose X hX using hex
  let f : Cl H 3 (δ.δ 0).δ → ℝ := fun z => (wt z.out : ℝ) * faceValue Θ hN (h.markedWeight hn hR 𝔉) dec b w z.out
  have key : ∀ p : BClass H × BClass H, ∑ x ∈ (h.over.finite_oneSolutions hn hR p.1).toFinset ×ˢ (h.over.finite_oneSolutions hn hR p.2).toFinset, pairSum h hn hR 𝔉 Θ hN dec b w x.1.out x.2.out =
      ∑ z ∈ hfin.toFinset, if ((X z).1.out.cls, (X z).2.out.cls) = p then f z else 0 := fun p => by
    have e : ∀ x ∈ (h.over.finite_oneSolutions hn hR p.1).toFinset ×ˢ (h.over.finite_oneSolutions hn hR p.2).toFinset, _ := fun x hx => h.pairSum_eq_sum hn hR 𝔉 Θ hN dec hb w hfin X (fun z hz => (hX z hz).2.2) (v := x.1) (u := x.2) ((h.over.finite_oneSolutions hn hR p.1).mem_toFinset.1 (Finset.mem_product.1 hx).1).2 ((h.over.finite_oneSolutions hn hR p.2).mem_toFinset.1 (Finset.mem_product.1 hx).2).2
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨r1, r2, -⟩ := hX z (hfin.mem_toFinset.1 hz)
    refine (Finset.sum_ite_eq _ (X z) fun _ => f z).trans (if_congr ?_ rfl rfl)
    rw [Finset.mem_product, Finite.mem_toFinset, Finite.mem_toFinset, Prod.ext_iff]
    exact ⟨fun h1 => ⟨h1.1.1, h1.2.1⟩, fun h1 => ⟨⟨h1.1, r1⟩, h1.2, r2⟩⟩
  rw [finsum_congr fun p : BClass H × BClass H => (h.faceTerm_eq_pairs hn hR 𝔉 Θ hΘ L hL hN dec eN.1 eP.1 hw p.1 p.2).trans (key p), finsum_sum_comm]
  · refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (h.sum_faceValue hn hR 𝔉 Θ hΘ L hL hN dec hcl eN eP hw hfin)
    rw [finsum_eq_single _ ((X z).1.out.cls, (X z).2.out.cls) fun p hp => if_neg fun e => hp e.symm, if_pos rfl]
  · exact fun z _ => (finite_singleton ((X z).1.out.cls, (X z).2.out.cls)).subset fun p hp => by
      by_contra h1
      exact hp (if_neg fun e => h1 e.symm)

/-- **The identity of the faces for functions**: if all `Θ_i` are closed forms of degree `0`, then `FaceIdentity` holds. -/
theorem faceIdentity_of_functions (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hd : ∀ i, d i = 0) : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).FaceIdentity d := fun _ hb eN eP _ _ _ =>
  h.faceIdentity_degree_zero hn hR 𝔉 Θ hΘ L hL hN hcl hb eN eP (List.sum_eq_zero fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hd i)

end ConsistentPerturbation

end SFT
