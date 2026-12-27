import SFT.Building.InterleaveCylCore
import SFT.Building.InterleaveStrandPart

/-!
# Interleaving: maps which are trivial cylinders on the floors of a column

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

* `IsCylForm`: the map of the limit on a trivial cylinder, in a global coordinate `φ`, is `(T s + c, γ(k t + m))`.
* `FamConv.ReadsOn`: maps `(a, u)` on the glued surface are, on this cylinder, the map of the limit moved by a constant `e` (in `ℝ` and along the orbit).
* **`FamConv.readsOn_step`**: through a neck the constants tend to `0` with those on the floor below.
* **`FamConv.hasIface_of_readsOn`**, **`FamConv.hasFree_of_readsOn`**, **`FamConv.cylReads_of_readsOn`**: the coordinates at the interface pairs and the free punctures, and the convergence on the cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-! ## 1. The map of the limit on a trivial cylinder -/

/-- **The map of the limit on the trivial cylinder with the punctures `q` and `p`** in the coordinate `φ`, and the discs at the punctures in this coordinate. -/
structure IsCylForm (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0) (P : orbits H) (γ : EmbeddedLoop E Q) (q p : (NodedSurface.sigma Y).S) (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (c d₁ d₂ : ℝ × ℝ) : Prop where
  pair : B.IsCylPair q p
  orbit : B.orbit p = some P
  orbit' : B.orbit q = some P
  coord : (NodedSurface.sigma Y).IsCylCoord p q φ φ'
  map : ∀ r, mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar φ r) = stdEnd (loopR (L.emb ∘ γ.1)) P.1.T P.1.k c.1 c.2 r
  discs : IsCoordDiscs 𝔅 p q φ φ' d₁ d₂

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The trivial cylinders of the limit have this form. -/
theorem exists_isCylForm (hv : IsCenter 𝔅 L v₀) (hγ : γ ∈ P.1.reps) {q p : (NodedSurface.sigma Y).S} (hp : B.IsCylPair q p) (hP : B.orbit p = some P) (hd : IsOrbitCylDiscs 𝔅 p q) : ∃ φ φ' c d₁ d₂, IsCylForm 𝔅 L v₀ P γ q p φ φ' c d₁ d₂ := by
  obtain ⟨φ, φ', hc, ⟨P', hP', γ', hγ', c, hf⟩, d₁, d₂, hdd⟩ := hd
  obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
  obtain ⟨θ, hθ⟩ := (P.1.mem_reps_iff hγ).1 hγ'
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hon : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent q → y = q ∨ y = p := fun y hy hy' => pts_of_cylPair hB hp hy hy'
  refine ⟨φ, φ', (c, m), d₁, d₂, hp, hP, by rw [hp.orbit_eq hB] at hP; exact hP, hc, fun r => ?_, hdd⟩
  rw [hv.1 _ (FamConv.cylCoord_notMem hon (.inr hc) r), (hf r).1, (hf r).2]
  refine Prod.ext rfl ?_
  change L.emb (γ'.1 _) = L.emb (γ.1 ((((P.1.k : ℕ) : ℤ) * r.2 + m : ℝ) : S1))
  rw [hθ, AddCircle.coe_add]
  rfl

namespace IsCylForm

variable {q p : (NodedSurface.sigma Y).S} {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {c d₁ d₂ : ℝ × ℝ}

/-- The puncture at the end `d` of the cylinder. -/
def pt (q p : (NodedSurface.sigma Y).S) (d : Bool) : (NodedSurface.sigma Y).S := cond d p q

/-- The disc at the end `d` in the coordinate of the cylinder. -/
def at' (d₁ d₂ : ℝ × ℝ) (d : Bool) (r : ℝ × ℝ) : ℝ × ℝ := cond d (r + d₁) (-(r + d₂))

/-- The constants at the end `d`. -/
def cE (P : orbits H) (c d₁ d₂ : ℝ × ℝ) (d : Bool) : ℝ × ℝ := cond d (c.1 + P.1.T * d₁.1, c.2 + (P.1.k : ℤ) * d₁.2) (c.1 - P.1.T * d₂.1, c.2 - (P.1.k : ℤ) * d₂.2)

lemma cE_add (e : ℝ × ℝ) (d : Bool) : cE P (c + e) d₁ d₂ d = cE P c d₁ d₂ d + e := by
  cases d <;> exact Prod.ext (by simp only [cE, cond_true, cond_false, Prod.fst_add]; ring) (by simp only [cE, cond_true, cond_false, Prod.snd_add]; ring)

lemma std_at (g : ℝ → RN N) (d : Bool) (r : ℝ × ℝ) : stdEnd g P.1.T P.1.k c.1 c.2 (at' d₁ d₂ d r) = stdEnd g (sgn d * P.1.T) (sgnK d P.1.k) (cE P c d₁ d₂ d).1 (cE P c d₁ d₂ d).2 r := by
  cases d
  · exact Prod.ext (by simp only [stdEnd, at', cE, cond_false, sgn_false, Prod.fst_neg, Prod.fst_add]; ring) (by simp only [stdEnd, at', cE, cond_false, sgnK, Prod.snd_neg, Prod.snd_add]; congr 1; push_cast; ring)
  · exact Prod.ext (by simp only [stdEnd, at', cE, cond_true, sgn_true, Prod.fst_add]; ring) (by simp only [stdEnd, at', cE, cond_true, sgnK, if_true, Prod.snd_add]; congr 1; ring)

variable (F : IsCylForm 𝔅 L v₀ P γ q p φ φ' c d₁ d₂)
include F

lemma pt_orbit (d : Bool) : B.orbit (pt q p d) = some P := by cases d; exacts [F.orbit', F.orbit]

lemma pt_mem (d : Bool) : pt q p d ∈ (endSystem δ hB).pts := by
  cases d
  exacts [(mem_pts_iff hB).2 (.inl (.inr F.pair.1)), (mem_pts_iff hB).2 (.inl (.inl F.pair.2.1))]

lemma polar_eq (d : Bool) {r : ℝ × ℝ} (hr : 0 ≤ r.1) : (NodedSurface.sigma Y).polar (𝔅.chart (pt q p d)) r = (NodedSurface.sigma Y).polar φ (at' d₁ d₂ d r) := by
  cases d
  · exact (F.discs.up r hr).trans (F.coord.polar_neg _)
  · exact F.discs.low r hr

lemma floor_eq (r : ℝ × ℝ) : flo hB ((NodedSurface.sigma Y).polar φ r) = flo hB p :=
  Fin.ext (hB.floor_component (by
    have h1 : IsPreconnected (range φ.symm) := isPreconnected_range (contMDiff_symm_of_univ F.coord.pos F.coord.target).continuous
    exact h1.subset_connectedComponent ⟨0, F.coord.symm_zero⟩ ⟨_, rfl⟩))

lemma floor_pt (d : Bool) : flo hB (pt q p d) = flo hB p := by
  cases d
  · exact Fin.ext (F.pair.floor_eq hB).symm
  · rfl

/-- The map of the limit at an end of the cylinder. -/
lemma isAsym (d : Bool) : AtEnd 𝔅 L v₀ d P γ (pt q p d) (cE P c d₁ d₂ d) := isAsym_std _ _ fun r hr => by
  change mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (pt q p d)) r) = _
  rw [F.polar_eq d hr, F.map, std_at]

lemma rem_eq_zero {d : Bool} {z : IfacePair B} (hz : src d z = pt q p d) (hγ : L.γ z.1.1 = γ.1) {r : ℝ × ℝ} (hr : 0 ≤ r.1) : rem 𝔅 L v₀ d z r = 0 := by
  have hP : B.orbit z.1.1 = some P := by
    have h1 := F.pt_orbit d
    rwa [← hz, orbit_src hB d z] at h1
  have h2 : ∀ r : ℝ × ℝ, 0 ≤ r.1 → mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (src d z)) r) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (cst v₀ d z).1 (cst v₀ d z).2 r + rem 𝔅 L v₀ d z r := fun r hr => by
    have h3 := mapOf_src 𝔅 L v₀ d z hP hr
    rwa [hγ] at h3
  exact IsAsym.rem_eq (L.embedding.injective.comp γ.2.inj) (c := cst v₀ d z) (c' := cE P c d₁ d₂ d) (R := rem 𝔅 L v₀ d z) (R' := fun _ => 0) h2 (fun _ h => tail_rem _ _ _ _ _ h)
    (fun r hr => by rw [hz, F.polar_eq d hr, F.map, std_at, add_zero]) (fun ε hε => ⟨0, le_rfl, fun p _ => by rw [norm_zero]; exact hε.le⟩) hr

lemma cst_eq_cE {d : Bool} {z : IfacePair B} (hz : src d z = pt q p d) (hγ : L.γ z.1.1 = γ.1) : (cst v₀ d z).1 = (cE P c d₁ d₂ d).1 ∧ ∃ j : ℤ, (cst v₀ d z).2 = (cE P c d₁ d₂ d).2 + j :=
  IsAsym.unique (L.embedding.injective.comp γ.2.inj) (atEnd_src (𝔅 := 𝔅) (v₀ := v₀) d z (by rw [← orbit_src hB d z, hz]; exact F.pt_orbit d) hγ) (by rw [hz]; exact F.isAsym d)

/-- The discs and the cylinder. -/
lemma cylDiscs : CylDiscs hB 𝔅 q p (fun r => (NodedSurface.sigma Y).polar φ (r - d₂)) (d₂ + d₁) :=
  CylDiscs.of_cylCoord (F.pt_mem false) (F.pt_mem true) (fun _ hy hy' => pts_of_cylPair hB F.pair hy hy') (.inr F.coord) ⟨F.discs.up, F.discs.low⟩

end IsCylForm

/-! ## 2. Maps on the glued surfaces -/

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {q p : (NodedSurface.sigma Y).S} {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {c d₁ d₂ : ℝ × ℝ}

/-- **The map `(a, u)` on the glued surface is, on the cylinder with the coordinate `φ`, `(T s + e.1, γ(k t + e.2))`**, measured from the floor of the cylinder. -/
def ReadsOn (C : FamConv 𝓕 L β v₀ l αs) (P : orbits H) (γ : EmbeddedLoop E Q) (φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (i : ι) (a : (C.srf i).S → ℝ) (u : (C.srf i).S → Q) (e : ℝ × ℝ) : Prop :=
  ∀ r, (NodedSurface.sigma Y).polar φ r ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) → C.rdH i (C.r i) a u ((NodedSurface.sigma Y).polar φ r) = stdEnd (loopR (L.emb ∘ γ.1)) P.1.T P.1.k e.1 e.2 r

variable (C : FamConv 𝓕 L β v₀ l αs)

/-- The reading at an end of the cylinder. -/
lemma ReadsOn.at_end (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) {i : ι} {a : (C.srf i).S → ℝ} {u : (C.srf i).S → Q} {e : ℝ × ℝ} (h : C.ReadsOn P γ φ i a u e) (d : Bool) {r : ℝ × ℝ} (hr : 0 ≤ r.1)
    (hm : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (IsCylForm.pt q p d)) r ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)) :
    C.rdH i (C.r i) a u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (IsCylForm.pt q p d)) r) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (IsCylForm.cE P e d₁ d₂ d).1 (IsCylForm.cE P e d₁ d₂ d).2 r := by
  rw [F.polar_eq d hr] at hm ⊢
  rw [h _ hm, IsCylForm.std_at]

lemma loopR_inj {x y : ℝ} (h : loopR (L.emb ∘ γ.1) x = loopR (L.emb ∘ γ.1) y) : ∃ j : ℤ, x = y + j := by
  have h2 : (x : S1) = (y : S1) := γ.2.inj (L.embedding.injective h)
  have h3 : ((x - y : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, h2, sub_self]
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h3
  exact ⟨j, by simp at hj; linarith⟩

/-- **Through a neck the constants tend to `0`** with the constants on the floor below. -/
theorem readsOn_step (z : IfacePair B) (hLγ : L.γ z.1.1 = γ.1) {q₀ p₀ : (NodedSurface.sigma Y).S} {φ₀ φ₀' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {c₀ d₁₀ d₂₀ : ℝ × ℝ}
    (F₀ : IsCylForm 𝓕.𝔅 L v₀ P γ q₀ p₀ φ₀ φ₀' c₀ d₁₀ d₂₀) (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) (hz : z.1.1 = p₀) (hz' : z.1.2 = q) (hpos : ∀ᶠ i in l, 0 < C.rr z i) {a : ∀ i, (C.srf i).S → ℝ} {u : ∀ i, (C.srf i).S → Q}
    {e₀ : ι → ℝ × ℝ} (he₀ : Tendsto e₀ l (𝓝 0)) (h₀ : ∀ᶠ i in l, C.ReadsOn P γ φ₀ i (a i) (u i) (c₀ + e₀ i)) (h : ∀ᶠ i in l, ∃ e, C.ReadsOn P γ φ i (a i) (u i) e) :
    ∃ e : ι → ℝ × ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l, C.ReadsOn P γ φ i (a i) (u i) (c + e i) := by
  have hP : B.orbit z.1.1 = some P := by rw [hz]; exact F₀.orbit
  have t := fun d => ((continuous_cstW d P.1.k).tendsto _).comp (C.parI_lim z)
  refine ⟨fun i => e₀ i + ((cstW false P.1.k ((C.P i).1 z) - cstW true P.1.k ((C.P i).1 z)) - (cst v₀ false z - cst v₀ true z)), ?_, ?_⟩
  · have h1 := he₀.add (((t false).sub (t true)).sub_const (cst v₀ false z - cst v₀ true z))
    rw [← cst_eq v₀ _ z hP, ← cst_eq v₀ _ z hP, sub_self, add_zero] at h1
    exact h1
  obtain ⟨a1, j₁, a2⟩ := F₀.cst_eq_cE (d := true) (z := z) hz hLγ
  obtain ⟨b1, j₂, b2⟩ := F.cst_eq_cE (d := false) (z := z) hz' hLγ
  filter_upwards [h₀, h, hpos, C.eventually_goodDom C.strFix_empty, C.const_neck z hP true, C.eventually_len z 2] with i k1 ⟨e, k2⟩ k3 G k4 k5
  obtain ⟨g1, j₃, g2⟩ := k4 k3
  have hl := k5 k3
  have m1 := G.polar_mem z false (p := (1, 0)) zero_le_one fun _ => by change (1 : ℝ) < _; linarith
  have m2 := G.polar_mem z true (p := (C.len z i, C.twi z i) - (1, 0)) (by change 0 ≤ C.len z i - 1; linarith) fun _ => by change C.len z i - 1 < _; linarith
  have h1 := G.pr_same true z k3 (p := (1, 0)) one_pos (by change (1 : ℝ) < _; linarith)
  change (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) _ ∈ _ at m1
  change (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) _ ∈ _ at m2
  change 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) _) = 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) _) at h1
  have h2 := C.rdB_pr (a := a i) (u := u i) (x := z.1.2) (x' := z.1.1) h1.symm
  rw [C.rdB_eq (flo_polar 𝓕.𝔅 hB (iface_mem_pts z).2 (by change 0 ≤ C.len z i - 1; linarith)), C.rdB_eq (flo_polar 𝓕.𝔅 hB (iface_mem_pts z).1 zero_le_one)] at h2
  rw [hz] at m1
  rw [hz'] at m2
  have r1 := ReadsOn.at_end C F₀ k1 true zero_le_one m1
  have r2 := ReadsOn.at_end C F k2 false (by change 0 ≤ C.len z i - 1; linarith) m2
  rw [show IsCylForm.pt q₀ p₀ true = z.1.1 from hz.symm] at r1
  rw [show IsCylForm.pt q p false = z.1.2 from hz'.symm] at r2
  rw [r1, r2] at h2
  have h3 := congrArg Prod.fst h2
  obtain ⟨j₄, h4⟩ := loopR_inj (congrArg Prod.snd h2)
  simp only [stdEnd, tShift, IsCylForm.cE, cond_true, cond_false, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, sgn_true, sgn_false, sgnK, src, dst, Bool.not_true] at h3 h4 g1 g2 a1 a2 b1 b2
  have e1 : e.1 = (c + (e₀ i + ((cstW false P.1.k ((C.P i).1 z) - cstW true P.1.k ((C.P i).1 z)) - (cst v₀ false z - cst v₀ true z)))).1 := by
    simp only [Prod.fst_add, Prod.fst_sub]
    linarith
  have e2 : e.2 = (c + (e₀ i + ((cstW false P.1.k ((C.P i).1 z) - cstW true P.1.k ((C.P i).1 z)) - (cst v₀ false z - cst v₀ true z)))).2 + ((j₃ + j₂ - j₁ + j₄ : ℤ) : ℝ) := by
    simp only [Prod.snd_add, Prod.snd_sub]
    push_cast at h4 g2 a2 b2 ⊢
    linarith
  intro r hr
  rw [k2 r hr, e1, e2, stdEnd_int]

/-- The bounded parts of the cylinder lie in the domain of the projection. -/
lemma eventually_polar_mem (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) (S₀ : ℝ) : ∀ᶠ i in l, ∀ r : ℝ × ℝ, |r.1| ≤ S₀ → (NodedSurface.sigma Y).polar φ r ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := by
  have hl : ∀ᶠ i in l, ∀ z, 0 < C.rr z i → S₀ + |d₁.1| + |d₂.1| < C.len z i := by
    have := Fintype.ofFinite (IfacePair B)
    exact eventually_all.2 fun z => C.eventually_len z _
  have hend : ∀ d : Bool, (∃ z, src d z = IsCylForm.pt q p d) ∨ IsCylForm.pt q p d ∈ B.neg ∪ B.pos := fun d => by
    cases d
    · rcases F.pair.1 with h | ⟨w, h⟩
      · exact .inr (.inl h)
      · exact .inl ⟨⟨(w, q), h⟩, rfl⟩
    · rcases F.pair.2.1 with h | ⟨w, h⟩
      · exact .inr (.inr h)
      · exact .inl ⟨⟨(p, w), h⟩, rfl⟩
  filter_upwards [C.eventually_goodDom C.strFix_empty, hl] with i G k r hr
  have hr' := abs_le.1 hr
  have a1 := neg_abs_le d₁.1
  have a2 := le_abs_self d₁.1
  have a3 := neg_abs_le d₂.1
  have a4 := le_abs_self d₂.1
  have key : ∀ (d : Bool) (r : ℝ × ℝ), 0 ≤ r.1 → r.1 ≤ S₀ + |d₁.1| + |d₂.1| → (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (IsCylForm.pt q p d)) r ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := fun d r hr hr' => by
    rcases hend d with ⟨z, hz⟩ | h
    · rw [← hz, ← pairPt_src]; exact G.polar_mem z (!d) hr fun h => hr'.trans_lt (k z h)
    · exact G.free_mem h hr
  rcases le_or_gt d₁.1 r.1 with h1 | h1
  · have h2 := key true (r - d₁) (sub_nonneg.2 h1) (by change r.1 - d₁.1 ≤ _; linarith)
    rw [F.polar_eq true (sub_nonneg.2 h1)] at h2
    rwa [show IsCylForm.at' d₁ d₂ true (r - d₁) = r from sub_add_cancel _ _] at h2
  rcases le_or_gt r.1 (-d₂.1) with h2 | h2
  · have h4 : 0 ≤ (-r - d₂).1 := by change 0 ≤ -r.1 - d₂.1; linarith
    have h3 := key false (-r - d₂) h4 (by change -r.1 - d₂.1 ≤ _; linarith)
    rw [F.polar_eq false h4] at h3
    rwa [show IsCylForm.at' d₁ d₂ false (-r - d₂) = r by change -(-r - d₂ + d₂) = r; abel] at h3
  · have h3 := F.cylDiscs.core (r + d₂) (by change -2 < r.1 + d₂.1; linarith) (by change r.1 + d₂.1 < d₂.1 + d₁.1 + 2; linarith)
    rw [add_sub_cancel_right] at h3
    refine coreSet_subset_dom G.dom (T := ∅) zero_le_two (fun j hj => G.len j hj) ⟨notMem_empty _, fun x hx hx' => h3 ?_⟩
    exact mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, image_mono ball_subset_closedBall hx'⟩

/-- **The convergence on the cylinder.** -/
theorem cylReads_of_readsOn (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) {a : ∀ i, (C.srf i).S → ℝ} {u : ∀ i, (C.srf i).S → Q} {e : ι → ℝ × ℝ} (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, C.ReadsOn P γ φ i (a i) (u i) (c + e i)) : CylReads δ N B l (fun i => C.rdH i (C.r i) (a i) (u i)) (mapOf δ 𝓕.𝔅 L hB v₀) p q := by
  refine ⟨φ, φ', F.coord, some P, L.emb ∘ γ.1, P.1.T, P.1.k, c, F.orbit, (L.smooth.comp γ.2.smooth).contDiff, F.map, fun S₀ _ => ⟨fun i => c + e i, fun _ => 0, by simpa using he.const_add c, tendsto_const_nhds, ?_⟩⟩
  filter_upwards [h, C.eventually_polar_mem F S₀] with i h1 h2 r hr
  rw [h1 r (h2 r hr), halfP_zero_val, add_zero]

/-- **The coordinates at an interface pair** between two such cylinders. -/
theorem hasIface_of_readsOn (hβ : IsCutoff β) (z : IfacePair B) (hLγ : L.γ z.1.1 = γ.1) {q₀ p₀ : (NodedSurface.sigma Y).S} {φ₀ φ₀' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {c₀ d₁₀ d₂₀ : ℝ × ℝ}
    (F₀ : IsCylForm 𝓕.𝔅 L v₀ P γ q₀ p₀ φ₀ φ₀' c₀ d₁₀ d₂₀) (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) (hz : z.1.1 = p₀) (hz' : z.1.2 = q) (hpos : ∀ᶠ i in l, 0 < C.rr z i) {a : ∀ i, (C.srf i).S → ℝ} {u : ∀ i, (C.srf i).S → Q}
    {e₀ : ι → ℝ × ℝ} (he₀ : Tendsto e₀ l (𝓝 0)) (h₀ : ∀ᶠ i in l, C.ReadsOn P γ φ₀ i (a i) (u i) (c₀ + e₀ i)) : C.HasIface a u z := by
  have hP : B.orbit z.1.1 = some P := by rw [hz]; exact F₀.orbit
  obtain ⟨a1, j, a2⟩ := F₀.cst_eq_cE (d := true) (z := z) hz hLγ
  refine C.hasIface_of_low hβ z hP hpos (ci := fun i => cst v₀ true z + e₀ i) (by simpa using he₀.const_add (cst v₀ true z)) (ax := fun _ => 0) (ay := fun _ => 0) tendsto_const_nhds tendsto_const_nhds (R := C.len z) (ϑ := C.twi z) (A := fun _ => 0) (a := fun _ => 0) ?_
    (.inr ⟨.of_forall fun _ => ⟨rfl, rfl⟩, fun r hr => ?_⟩) (.inr ⟨.of_forall fun i => ⟨by ring, by ring⟩, fun r hr => ?_⟩)
  · filter_upwards [h₀, C.eventually_goodDom C.strFix_empty] with i k1 G
    refine ⟨le_rfl, by linarith, fun r hr hr' => ?_⟩
    have m1 := G.polar_mem z false hr fun _ => hr'
    change (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) _ ∈ _ at m1
    rw [hz] at m1
    have r1 := ReadsOn.at_end C F₀ k1 true hr m1
    rw [show IsCylForm.pt q₀ p₀ true = z.1.1 from hz.symm, IsCylForm.cE_add, sgn_true, one_mul] at r1
    rw [C.rdB_eq (flo_polar 𝓕.𝔅 hB (iface_mem_pts z).1 hr), r1, hLγ, glRem, halfP_zero_val, halfP_zero_val, smul_zero, smul_zero, add_zero, add_zero, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, a1, a2, add_right_comm, stdEnd_int]
    rfl
  · rw [halfP_zero_val]; exact F₀.rem_eq_zero (d := true) hz hLγ hr
  · rw [halfP_zero_val]; exact F.rem_eq_zero (d := false) hz' hLγ hr

/-- **The coordinates at a free puncture** of such a cylinder. -/
theorem hasFree_of_readsOn (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) (y : FreePunct B) (d : Bool) (hy : y.1 = IsCylForm.pt q p d) (hd : y.1 ∈ B.pos ↔ d = true) (hLγ : L.γ y.1 = γ.1) {a : ∀ i, (C.srf i).S → ℝ} {u : ∀ i, (C.srf i).S → Q}
    {e : ι → ℝ × ℝ} (he : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, C.ReadsOn P γ φ i (a i) (u i) (c + e i)) : C.HasFree a u y := by
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have hP : B.orbit y.1 = some P := by rw [hy]; exact F.pt_orbit d
  have s1 : ∀ r : ℝ × ℝ, 0 ≤ r.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y.1) r) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) ((ZSp.par v₀).2 y).1 ((ZSp.par v₀).2 y).2 r + halfP (freeH 𝓕.𝔅 L hB y v₀) (upP r) := fun r hr => by
    rw [← frStd_dir L hP hd hLγ]; exact mapOf_free 𝓕.𝔅 L hB y v₀ hr
  have t1 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖halfP (freeH 𝓕.𝔅 L hB y v₀) (upP p)‖ ≤ ε := fun _ h => tail_evP _ h
  have s2 : ∀ r : ℝ × ℝ, 0 ≤ r.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y.1) r) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (IsCylForm.cE P c d₁ d₂ d).1 (IsCylForm.cE P c d₁ d₂ d).2 r + 0 := fun r hr => by
    rw [hy, F.polar_eq d hr, F.map, IsCylForm.std_at, add_zero]
  have t2 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖(fun _ : ℝ × ℝ => (0 : Tgt N)) p‖ ≤ ε := fun ε hε => ⟨0, le_rfl, fun p _ => by rw [norm_zero]; exact hε.le⟩
  have h0 : freeH 𝓕.𝔅 L hB y v₀ = 0 := halfP_injective (funext fun z => by
    obtain ⟨p, hp, rfl, -⟩ := exists_upP z
    exact (IsAsym.rem_eq hinj s1 t1 s2 t2 hp).trans (halfP_zero_val _).symm)
  obtain ⟨e1, j, e2⟩ := IsAsym.unique hinj ⟨_, s1, t1⟩ ⟨_, s2, t2⟩
  refine ⟨fun i => (ZSp.par v₀).2 y + e i, fun _ => 0, by simpa using he.const_add ((ZSp.par v₀).2 y), by rw [h0]; exact tendsto_const_nhds, ?_⟩
  filter_upwards [h, C.eventually_goodDom C.strFix_empty] with i k1 G r hr
  have m1 := G.free_mem y.2 hr
  rw [hy] at m1
  have r1 := ReadsOn.at_end C F k1 d hr m1
  rw [← hy, IsCylForm.cE_add] at r1
  rw [r1, frStd_dir L hP hd hLγ, halfP_zero_val, add_zero, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, e1, e2, add_right_comm, stdEnd_int]

end FamConv

end SFT
