import SFT.Building.PiecesLink
import SFT.Building.InterleaveRetarget

/-!
# Interleaving: the reading of a map along a chain of necks and trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

A chain `w` of necks and trivial cylinders is one long end.  If a map on the glued surface is `(±T s + c, γ(±k t + m)) + G(s, t)` on this long end, then it has the same form at every neck and on every cylinder of the
chain, with constants which are computed from the lengths and the twists of the necks.

* `AtEnd`: the asymptotic constants of the limit map at a puncture, in a direction `d`;
* `IsWalk.exists_const`: **the constants along a chain converge** to the constants of the limit at its end;
* `FamConv.rdB`: the reading of a map `(a, u)` on the glued surface, measured from a floor;
* **`FamConv.exists_strand_step`**: the reading at the neck and on the cylinder of every step of the chain;
* **`FamConv.exists_strand_end`**: the reading at the last puncture of the chain.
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

/-! ## 1. The constants of the limit -/

section Const

variable {g : ℝ → RN N} {τ : ℝ} {κ : ℤ}

lemma stdEnd_add (g : ℝ → RN N) (τ : ℝ) (κ : ℤ) (c m : ℝ) (p q : ℝ × ℝ) : stdEnd g τ κ c m (q + p) = stdEnd g τ κ (c + τ * q.1) (m + κ * q.2) p :=
  Prod.ext (by simp only [stdEnd, Prod.fst_add]; ring) (by simp only [stdEnd, Prod.snd_add]; congr 1; ring)

lemma stdEnd_sub (g : ℝ → RN N) (τ : ℝ) (κ : ℤ) (c m : ℝ) (p q : ℝ × ℝ) : stdEnd g τ κ c m (q - p) = stdEnd g (-τ) (-κ) (c + τ * q.1) (m + κ * q.2) p :=
  Prod.ext (by simp only [stdEnd, Prod.fst_sub]; ring) (by simp only [stdEnd, Prod.snd_sub]; congr 1; push_cast; ring)

lemma stdEnd_int {γ₀ : S1 → RN N} (τ : ℝ) (κ : ℤ) (c m : ℝ) (j : ℤ) (p : ℝ × ℝ) : stdEnd (loopR γ₀) τ κ c (m + j) p = stdEnd (loopR γ₀) τ κ c m p :=
  Prod.ext rfl (by
    simp only [stdEnd]
    rw [← add_assoc]
    change γ₀ ((κ * p.2 + m + j : ℝ) : S1) = γ₀ ((κ * p.2 + m : ℝ) : S1)
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (j : ℝ))).2 ⟨j, by simp⟩, add_zero])

/-- The function `f` is `(τ s + c, g(κ t + m))` up to a remainder which tends to `0`. -/
def IsAsym (g : ℝ → RN N) (τ : ℝ) (κ : ℤ) (f : ℝ × ℝ → Tgt N) (c : ℝ × ℝ) : Prop :=
  ∃ R : ℝ × ℝ → Tgt N, (∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd g τ κ c.1 c.2 p + R p) ∧ ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖R p‖ ≤ ε

/-- **The constants are unique**, the phase up to an integer. -/
theorem IsAsym.unique {γ₀ : S1 → RN N} (hinj : Injective γ₀) {f : ℝ × ℝ → Tgt N} {c c' : ℝ × ℝ} (h : IsAsym (loopR γ₀) τ κ f c) (h' : IsAsym (loopR γ₀) τ κ f c') : c.1 = c'.1 ∧ ∃ j : ℤ, c.2 = c'.2 + j := by
  obtain ⟨R, h1, h2⟩ := h
  obtain ⟨R', h1', h2'⟩ := h'
  constructor
  · by_contra hne
    have h3 : 0 < |c.1 - c'.1| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨S, hS, a⟩ := h2 (|c.1 - c'.1| / 3) (by positivity)
    obtain ⟨S', hS', a'⟩ := h2' (|c.1 - c'.1| / 3) (by positivity)
    have h4 := (h1 (max S S', 0) (hS.trans (le_max_left _ _))).symm.trans (h1' (max S S', 0) (hS.trans (le_max_left _ _)))
    have h5 := congrArg Prod.fst h4
    simp only [stdEnd, Prod.fst_add] at h5
    have h6 := (norm_fst_le _).trans (a (max S S', 0) (le_max_left _ _))
    have h7 := (norm_fst_le _).trans (a' (max S S', 0) (le_max_right _ _))
    rw [Real.norm_eq_abs] at h6 h7
    have h8 : c.1 - c'.1 = (R' (max S S', 0)).1 - (R (max S S', 0)).1 := by linarith
    have h9 := abs_sub (R' (max S S', 0)).1 (R (max S S', 0)).1
    rw [← h8] at h9
    linarith
  · have a1 := ph_of_rem (g := loopR γ₀) (θ := 0) (fun t => by rw [add_zero]) h1 h2
    have a2 := ph_of_rem (g := loopR γ₀) (θ := 0) (fun t => by rw [add_zero]) h1' h2'
    obtain ⟨j, hj⟩ := a1.unique hinj a2
    exact ⟨j, by linarith⟩

lemma isAsym_std (f : ℝ × ℝ → Tgt N) (c : ℝ × ℝ) (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd g τ κ c.1 c.2 p) : IsAsym g τ κ f c :=
  ⟨fun _ => 0, fun p hp => by rw [h p hp, add_zero], fun ε hε => ⟨0, le_rfl, fun p _ => by rw [norm_zero]; exact hε.le⟩⟩

/-- Equal constants give equal remainders. -/
theorem IsAsym.rem_eq {γ₀ : S1 → RN N} (hinj : Injective γ₀) {f R R' : ℝ × ℝ → Tgt N} {c c' : ℝ × ℝ} (h1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd (loopR γ₀) τ κ c.1 c.2 p + R p) (h2 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖R p‖ ≤ ε)
    (h1' : ∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd (loopR γ₀) τ κ c'.1 c'.2 p + R' p) (h2' : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖R' p‖ ≤ ε) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : R p = R' p := by
  obtain ⟨e1, j, e2⟩ := IsAsym.unique hinj ⟨R, h1, h2⟩ ⟨R', h1', h2'⟩
  have h3 := (h1 p hp).symm.trans (h1' p hp)
  rw [e1, e2, stdEnd_int] at h3
  exact add_left_cancel h3

end Const

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0}

variable (𝔅 L v₀) in
/-- **The constants of the map `v₀` at the puncture `x`**, in the direction `d`, with the parametrization `γ` of the orbit `P`. -/
def AtEnd (d : Bool) (P : orbits H) (γ : EmbeddedLoop E Q) (x : (NodedSurface.sigma Y).S) (c : ℝ × ℝ) : Prop :=
  IsAsym (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (fun p => mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart x) p)) c

lemma sgnK_not (d : Bool) (k : ℕ) : sgnK (!d) k = -sgnK d k := by cases d <;> simp [sgnK]

/-- The constants at an interface pair. -/
theorem atEnd_src (d : Bool) (z : IfacePair B) {P : orbits H} (hP : B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : L.γ z.1.1 = γ.1) : AtEnd 𝔅 L v₀ d P γ (src d z) (cst v₀ d z) :=
  ⟨rem 𝔅 L v₀ d z, fun p hp => by rw [← hγ]; exact mapOf_src 𝔅 L v₀ d z hP hp, fun _ hε => tail_rem 𝔅 L v₀ d z hε⟩

/-- The constants where a chain enters a cylinder and where it leaves it. -/
theorem IsCylStep.atEnd {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} {σ : Step B} (h : IsCylStep 𝔅 L v₀ d P γ σ) (hγ : L.γ σ.z.1.1 = γ.1) :
    ∃ j : ℤ, AtEnd 𝔅 L v₀ d P γ σ.p ((cst v₀ (!d) σ.z).1 + sgn d * P.1.T * σ.e.1, (cst v₀ (!d) σ.z).2 + sgnK d P.1.k * σ.e.2 + j) := by
  obtain ⟨c, m, hm⟩ := h.map
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have h1 : AtEnd 𝔅 L v₀ (!d) P γ (src (!d) σ.z) (c, m) := isAsym_std _ _ fun p hp => by
    have h2 : (NodedSurface.sigma Y).polar (𝔅.chart (src (!d) σ.z)) p = σ.K (-p) := by rw [src_not]; exact h.discs.low p hp
    change mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (src (!d) σ.z)) p) = _
    rw [h2, hm, IsCylStep.sgn_not, sgnK_not, neg_mul]
    have h3 := stdEnd_sub (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m p 0
    rw [zero_sub] at h3
    rw [h3]; simp
  obtain ⟨e1, j, e2⟩ := IsAsym.unique hinj h1 (atEnd_src (𝔅 := 𝔅) (v₀ := v₀) (!d) σ.z h.orbit hγ)
  simp only at e1 e2
  refine ⟨j, isAsym_std _ _ fun p hp => ?_⟩
  change mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart σ.p) p) = _
  rw [h.discs.up p hp, hm, add_comm p, stdEnd_add, e1, e2]
  congr 1
  simp only []; ring

/-! ## 2. The constants along a chain -/

/-- The constants of the parameter `P` of an interface pair, in the direction `d`. -/
def cstW (d : Bool) (k : ℕ) (P : W4) : ℝ × ℝ := cond d (P.1, P.2.2.1) (P.2.1, P.2.2.1 + k * P.2.2.2)

lemma cst_eq (v : (ZSp δ hB N) 0) (d : Bool) (z : IfacePair B) {P : orbits H} (hP : B.orbit z.1.1 = some P) : cst v d z = cstW d P.1.k ((ZSp.par v).1 z) := by
  rw [← covOf_of hP]; cases d <;> rfl

lemma continuous_cstW (d : Bool) (k : ℕ) : Continuous (cstW d k) := by
  cases d
  · exact (continuous_fst.comp continuous_snd).prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).add (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  · exact continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- **The change of the constants at one neck.** -/
theorem const_neck (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (hP : B.orbit z.1.1 = some P) (d : Bool) : ∀ᶠ i in l, 0 < C.rr z i →
    sgn d * P.1.T * C.len z i + (gluedShift (C.r i) (flo hB (src d z)) - gluedShift (C.r i) (flo hB (dst d z))) = (cstW (!d) P.1.k ((C.P i).1 z)).1 - (cstW d P.1.k ((C.P i).1 z)).1 ∧
      ∃ j : ℤ, sgnK d P.1.k * C.twi z i = (cstW (!d) P.1.k ((C.P i).1 z)).2 - (cstW d P.1.k ((C.P i).1 z)).2 + j := by
  filter_upwards [eventually_neck (ifaceOrb δ L hB z) (C.rr_lim z) (C.parI_lim z) 0] with i ⟨h1, _⟩ h0
  have hT : (ifaceOrb δ L hB z).T = P.1.T := perOf_of hP
  have e1 : P.1.T * C.len z i = expProfile (C.rr z i) + (((C.P i).1 z).2.1 - ((C.P i).1 z).1) := by
    rw [← hT]; exact mul_glLength_orbitGluing (ifaceOrb δ L hB z).T_pos h0 h1 _
  obtain ⟨j, hj⟩ : ∃ j : ℤ, C.twi z i = ((C.P i).1 z).2.2.2 + j := glTwist_orbitGluing h0 h1 _
  have e2 := (gluedShift_succ (r := C.r i) (ifaceIdx hB z)).2 h0.ne'
  rw [show (ifaceIdx hB z).succ = flo hB z.1.2 from Fin.ext z.2.2.symm, show (ifaceIdx hB z).castSucc = flo hB z.1.1 from Fin.ext rfl] at e2
  change _ = _ + expProfile (C.rr z i) at e2
  cases d
  · refine ⟨?_, -(P.1.k * j), ?_⟩
    · change sgn false * P.1.T * C.len z i + (gluedShift (C.r i) (flo hB z.1.2) - gluedShift (C.r i) (flo hB z.1.1)) = ((C.P i).1 z).1 - ((C.P i).1 z).2.1
      rw [e2, sgn_false, neg_one_mul, neg_mul, e1]; ring
    · change ((-(P.1.k : ℤ) : ℤ) : ℝ) * C.twi z i = ((C.P i).1 z).2.2.1 - (((C.P i).1 z).2.2.1 + P.1.k * ((C.P i).1 z).2.2.2) + _
      rw [hj]; push_cast; ring
  · refine ⟨?_, P.1.k * j, ?_⟩
    · change sgn true * P.1.T * C.len z i + (gluedShift (C.r i) (flo hB z.1.1) - gluedShift (C.r i) (flo hB z.1.2)) = ((C.P i).1 z).2.1 - ((C.P i).1 z).1
      rw [e2, sgn_true, one_mul, e1]; ring
    · change (((P.1.k : ℤ) : ℤ) : ℝ) * C.twi z i = ((C.P i).1 z).2.2.1 + P.1.k * ((C.P i).1 z).2.2.2 - ((C.P i).1 z).2.2.1 + _
      rw [hj]; push_cast; ring

/-- **The constants along a chain converge**: the change of the constants along a chain whose necks are glued, measured from the floors of its ends, tends to the difference of the constants of the limit; the phases are
considered up to integers. -/
theorem exists_const (C : FamConv 𝓕 L β v₀ l αs) (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y →
    ∀ {c c' : ℝ × ℝ}, AtEnd 𝓕.𝔅 L v₀ d P γ x c → AtEnd 𝓕.𝔅 L v₀ d P γ y c' → ∃ μ : ι → ℝ × ℝ, Tendsto μ l (𝓝 (c' - c)) ∧ ∀ᶠ i in l, C.Unbroken i w →
      sgn d * P.1.T * (C.tot i w).1 + (gluedShift (C.r i) (flo hB x) - gluedShift (C.r i) (flo hB y)) = (μ i).1 ∧ ∃ j : ℤ, sgnK d P.1.k * (C.tot i w).2 = (μ i).2 + j
  | [], x, y, hw, c, c', h, h' => by
    obtain rfl : x = y := hw
    obtain ⟨e1, j, e2⟩ := IsAsym.unique (L.embedding.injective.comp γ.2.inj) h' h
    exact ⟨fun _ => c' - c, tendsto_const_nhds, .of_forall fun i _ => ⟨by simp [tot, e1], -j, by simp [tot, e2]⟩⟩
  | σ :: w, x, y, hw, c, c', h, h' => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
    obtain ⟨j₁, hj₁⟩ := hσ.atEnd (hL _ hσ.orbit)
    obtain ⟨μ, hμ, k⟩ := exists_const C hL w hw hj₁ h'
    obtain ⟨e1, j₂, e2⟩ := IsAsym.unique hinj h (atEnd_src (𝔅 := 𝓕.𝔅) (v₀ := v₀) d σ.z hσ.orbit (hL _ hσ.orbit))
    refine ⟨fun i => μ i + (cstW (!d) P.1.k ((C.P i).1 σ.z) - cstW d P.1.k ((C.P i).1 σ.z) + (sgn d * P.1.T * σ.e.1, sgnK d P.1.k * σ.e.2 + j₁ - j₂)), ?_, ?_⟩
    · have t := fun d => ((continuous_cstW d P.1.k).tendsto _).comp (C.parI_lim σ.z)
      have h3 := hμ.add (((t (!d)).sub (t d)).add_const (sgn d * P.1.T * σ.e.1, sgnK d P.1.k * σ.e.2 + j₁ - j₂))
      rw [← cst_eq v₀ _ σ.z hσ.orbit, ← cst_eq v₀ _ σ.z hσ.orbit] at h3
      have h4 : c' - c = c' - ((cst v₀ (!d) σ.z).1 + sgn d * P.1.T * σ.e.1, (cst v₀ (!d) σ.z).2 + sgnK d P.1.k * σ.e.2 + j₁) + (cst v₀ (!d) σ.z - cst v₀ d σ.z + (sgn d * P.1.T * σ.e.1, sgnK d P.1.k * σ.e.2 + j₁ - j₂)) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sub, Prod.fst_add]; rw [e1]; ring
        · simp only [Prod.snd_sub, Prod.snd_add]; rw [e2]; ring
      rw [h4]; exact h3
    · filter_upwards [k, C.const_neck σ.z hσ.orbit d] with i k1 k2 h0
      obtain ⟨a1, j₃, a2⟩ := k1 fun τ hτ => h0 τ (List.mem_cons_of_mem _ hτ)
      obtain ⟨b1, j₄, b2⟩ := k2 (h0 σ List.mem_cons_self)
      have hf : flo hB σ.p = flo hB (dst d σ.z) := flo_end hσ.mem hσ.discs
      rw [hf] at a1
      refine ⟨?_, j₃ + j₄ - j₁ + j₂, ?_⟩
      · change sgn d * P.1.T * (C.len σ.z i + σ.e.1 + (C.tot i w).1) + _ = (μ i).1 + (_ - _ + _)
        linarith
      · change sgnK d P.1.k * (C.twi σ.z i + σ.e.2 + (C.tot i w).2) = (μ i).2 + (_ - _ + _) + _
        push_cast; linarith

/-! ## 3. The points on a chain -/

/-- The first part of a chain. -/
lemma walkPt_add (C : FamConv 𝓕 L β v₀ l αs) {i : ι} (w₂ : List (Step B)) : ∀ (w₁ : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w₁ y → C.Unbroken i w₁ → (∀ z, 0 < C.rr z i → 0 ≤ C.len z i) → 0 ≤ (C.tot i w₁).1 ∧
    ∀ q : ℝ × ℝ, 0 ≤ q.1 → C.walkPt i (w₁ ++ w₂) x (C.tot i w₁ + q) = C.walkPt i w₂ y q
  | [], x, y, hw, _, _ => by
    obtain rfl : x = y := hw
    exact ⟨le_rfl, fun q _ => by rw [tot, zero_add, List.nil_append]⟩
  | σ :: w, x, y, hw, h0, hl => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    obtain ⟨h1, h2⟩ := walkPt_add C w₂ w hw (fun τ hτ => h0 τ (List.mem_cons_of_mem _ hτ)) hl
    have h3 := hl σ.z (h0 σ List.mem_cons_self)
    have h4 := hσ.discs.nonneg
    refine ⟨by change 0 ≤ C.len σ.z i + σ.e.1 + (C.tot i w).1; positivity, fun q hq => ?_⟩
    rw [List.cons_append, C.walkPt_behind (h0 σ List.mem_cons_self) (by change _ ≤ C.len σ.z i + σ.e.1 + (C.tot i w).1 + q.1; linarith), behind_of_ge (by change _ ≤ C.len σ.z i + σ.e.1 + (C.tot i w).1 + q.1 - C.len σ.z i; linarith), ← h2 q hq]
    congr 1
    exact Prod.ext (by change C.len σ.z i + σ.e.1 + (C.tot i w).1 + q.1 - C.len σ.z i - σ.e.1 = (C.tot i w).1 + q.1; ring) (by change C.twi σ.z i + σ.e.2 + (C.tot i w).2 + q.2 - C.twi σ.z i - σ.e.2 = (C.tot i w).2 + q.2; ring)

/-! ## 4. The reading of a map on the glued surface -/

/-- The map `(a, u)` on the glued surface at the point which belongs to `y`, measured from the floor of `x`. -/
def rdB (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (a : (C.srf i).S → ℝ) (u : (C.srf i).S → Q) (x y : (NodedSurface.sigma Y).S) : Tgt N :=
  (a (𝓕.prP (C.pp i) y) - gluedShift (C.r i) (flo hB x), L.emb (u (𝓕.prP (C.pp i) y)))

lemma rdB_eq (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {a : (C.srf i).S → ℝ} {u : (C.srf i).S → Q} {x y : (NodedSurface.sigma Y).S} (h : flo hB y = flo hB x) : C.rdB i a u x y = C.rdH i (C.r i) a u y := by
  unfold rdB; rw [← h]; rfl

lemma rdB_pr (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {a : (C.srf i).S → ℝ} {u : (C.srf i).S → Q} {x x' y y' : (NodedSurface.sigma Y).S} (h : 𝓕.prP (C.pp i) y = 𝓕.prP (C.pp i) y') :
    C.rdB i a u x y = tShift (gluedShift (C.r i) (flo hB x') - gluedShift (C.r i) (flo hB x)) (C.rdB i a u x' y') := by
  unfold rdB; rw [h]; exact Prod.ext (by simp only [tShift]; ring) rfl

lemma tShift_std (s : ℝ) (g : ℝ → RN N) (τ : ℝ) (κ : ℤ) (c m : ℝ) (p : ℝ × ℝ) (w : Tgt N) : tShift s (stdEnd g τ κ c m p + w) = stdEnd g τ κ (c + s) m p + w :=
  Prod.ext (by simp only [tShift, stdEnd, Prod.fst_add]; ring) rfl

/-- The map `(a, u)` has the form `(±T s + c, γ(±k t + m)) + G(s, t)` on the chain `w` which begins at `x`, for `s ≥ 0` and, for `D`, `s < R`. -/
def StrandForm (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (P : orbits H) (γ : EmbeddedLoop E Q) (w : List (Step B)) (x : (NodedSurface.sigma Y).S) (i : ι) (a : (C.srf i).S → ℝ) (u : (C.srf i).S → Q) (R : WithTop ℝ) (c : ℝ × ℝ) (G : ℝ × ℝ → Tgt N) : Prop :=
  ∀ p : ℝ × ℝ, 0 ≤ p.1 → (p.1 : WithTop ℝ) < R → C.rdB i a u x (C.walkPt i w x p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c.1 c.2 p + G p

/-- **The form of a map behind the first part `w₁` of a chain.** -/
theorem exists_strand_behind (C : FamConv 𝓕 L β v₀ l αs) (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) {w₁ : List (Step B)} (w₂ : List (Step B)) {x y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x w₁ y)
    {c c' : ℝ × ℝ} (hc : AtEnd 𝓕.𝔅 L v₀ d P γ x c) (hc' : AtEnd 𝓕.𝔅 L v₀ d P γ y c') {ci : ι → ℝ × ℝ} (hci : Tendsto ci l (𝓝 c)) :
    ∃ ci' : ι → ℝ × ℝ, Tendsto ci' l (𝓝 c') ∧ ∀ᶠ i in l, C.Unbroken i w₁ → 0 ≤ (C.tot i w₁).1 ∧ ∀ a u R G, C.StrandForm d P γ (w₁ ++ w₂) x i a u R (ci i) G → ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((C.tot i w₁).1 + p.1 : ℝ) : WithTop ℝ) < R →
      C.rdB i a u y (C.walkPt i w₂ y p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (ci' i).1 (ci' i).2 p + G (C.tot i w₁ + p) := by
  obtain ⟨μ, hμ, k⟩ := C.exists_const hL w₁ hw hc hc'
  refine ⟨fun i => ci i + μ i, by simpa using hci.add hμ, ?_⟩
  have hl : ∀ᶠ i in l, ∀ z, 0 < C.rr z i → 0 ≤ C.len z i := by
    haveI := Fintype.ofFinite (IfacePair B)
    exact eventually_all.2 fun z => (C.eventually_len z 0).mono fun i h h' => (h h').le
  filter_upwards [k, hl] with i h1 h2 h0
  obtain ⟨e1, j, e2⟩ := h1 h0
  obtain ⟨h3, h4⟩ := C.walkPt_add w₂ w₁ hw h0 h2
  refine ⟨h3, fun a u R G h p hp hp' => ?_⟩
  have h5 := h (C.tot i w₁ + p) (add_nonneg h3 hp) hp'
  rw [h4 p hp, stdEnd_add] at h5
  rw [C.rdB_pr (x' := x) rfl, h5, tShift_std, e2, ← add_assoc, stdEnd_int]
  have e3 : (ci i).1 + sgn d * P.1.T * (C.tot i w₁).1 + (gluedShift (C.r i) (flo hB x) - gluedShift (C.r i) (flo hB y)) = (ci i + μ i).1 := by rw [Prod.fst_add, ← e1]; ring
  rw [e3]; rfl

lemma _root_.SFT.IsWalk.split {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} : ∀ {w₁ w₂ : List (Step B)} {x y : (NodedSurface.sigma Y).S}, IsWalk 𝔅 L v₀ d P γ x (w₁ ++ w₂) y → ∃ m, IsWalk 𝔅 L v₀ d P γ x w₁ m ∧ IsWalk 𝔅 L v₀ d P γ m w₂ y
  | [], _, x, _, h => ⟨x, rfl, h⟩
  | σ :: w, _, _, _, h => by
    obtain ⟨m, h1, h2⟩ := h.2.2.split
    exact ⟨m, ⟨h.1, h.2.1, h1⟩, h2⟩

/-- **The form of a map at a step of a chain**: on the neck and on the cylinder behind it. -/
theorem exists_strand_step (C : FamConv 𝓕 L β v₀ l αs) (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) {w₁ : List (Step B)} {σ : Step B} {w₂ : List (Step B)} {x y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x (w₁ ++ σ :: w₂) y)
    {c : ℝ × ℝ} (hc : AtEnd 𝓕.𝔅 L v₀ d P γ x c) {ci : ι → ℝ × ℝ} (hci : Tendsto ci l (𝓝 c)) (ℓ₀ : ℝ) :
    ∃ ci' : ι → ℝ × ℝ, Tendsto ci' l (𝓝 (cst v₀ d σ.z)) ∧ ∀ᶠ i in l, C.Unbroken i (w₁ ++ [σ]) → 0 ≤ (C.tot i w₁).1 ∧ ∀ a u R G, C.StrandForm d P γ (w₁ ++ σ :: w₂) x i a u R (ci i) G →
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < C.len σ.z i → (((C.tot i w₁).1 + p.1 : ℝ) : WithTop ℝ) < R →
        C.rdB i a u (src d σ.z) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d σ.z)) p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (ci' i).1 (ci' i).2 p + G (C.tot i w₁ + p)) ∧
      ∀ q : ℝ × ℝ, -C.len σ.z i < q.1 → q.1 ≤ σ.e.1 + ℓ₀ → (((C.tot i w₁).1 + (C.len σ.z i + q.1) : ℝ) : WithTop ℝ) < R →
        C.rdB i a u (dst d σ.z) (σ.K q) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) ((ci' i).1 + ((cstW (!d) P.1.k ((C.P i).1 σ.z)).1 - (cstW d P.1.k ((C.P i).1 σ.z)).1))
          ((ci' i).2 + ((cstW (!d) P.1.k ((C.P i).1 σ.z)).2 - (cstW d P.1.k ((C.P i).1 σ.z)).2)) q + G (C.tot i w₁ + ((C.len σ.z i, C.twi σ.z i) + q)) := by
  obtain ⟨m, hw₁, hw₂⟩ := hw.split
  obtain ⟨rfl, hσ, hw₂⟩ := hw₂
  obtain ⟨ci', h1, h2⟩ := C.exists_strand_behind hL (σ :: w₂) hw₁ hc (atEnd_src (𝔅 := 𝓕.𝔅) (v₀ := v₀) d σ.z hσ.orbit (hL _ hσ.orbit)) hci
  refine ⟨ci', h1, ?_⟩
  filter_upwards [h2, C.eventually_goodDom C.strFix_empty, C.behind_start hσ w₂ ℓ₀, C.const_neck σ.z hσ.orbit d] with i k1 G₀ k2 k3 h0
  have h0σ : 0 < C.rr σ.z i := h0 σ (by simp)
  obtain ⟨a1, a2⟩ := k1 fun τ hτ => h0 τ (by simp [hτ])
  obtain ⟨b1, j, b2⟩ := k3 h0σ
  refine ⟨a1, fun a u R G h => ⟨fun p hp hp' hR => ?_, fun q hq hq' hR => ?_⟩⟩
  · rw [← C.walkPt_disc (w := w₂) fun _ => hp']; exact a2 a u R G h p hp hR
  · have h3 := a2 a u R G h ((C.len σ.z i, C.twi σ.z i) + q) (by change 0 ≤ C.len σ.z i + q.1; linarith) hR
    have h4 := pr_behind G₀ hσ (w := w₂) h0σ (p := (C.len σ.z i, C.twi σ.z i) + q) (by change 0 < C.len σ.z i + q.1; linarith)
    rw [add_sub_cancel_left, k2 q hq'] at h4
    rw [C.rdB_pr (x' := src d σ.z) h4.symm, h3, stdEnd_add, tShift_std, b2, ← add_assoc, stdEnd_int]
    have e3 : (ci' i).1 + sgn d * P.1.T * C.len σ.z i + (gluedShift (C.r i) (flo hB (src d σ.z)) - gluedShift (C.r i) (flo hB (dst d σ.z))) =
        (ci' i).1 + ((cstW (!d) P.1.k ((C.P i).1 σ.z)).1 - (cstW d P.1.k ((C.P i).1 σ.z)).1) := by rw [← b1]; ring
    rw [e3]

/-- **The form of a map at the last puncture of a chain.** -/
theorem exists_strand_end (C : FamConv 𝓕 L β v₀ l αs) (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) {w : List (Step B)} {x y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x w y)
    {c c' : ℝ × ℝ} (hc : AtEnd 𝓕.𝔅 L v₀ d P γ x c) (hc' : AtEnd 𝓕.𝔅 L v₀ d P γ y c') {ci : ι → ℝ × ℝ} (hci : Tendsto ci l (𝓝 c)) :
    ∃ ci' : ι → ℝ × ℝ, Tendsto ci' l (𝓝 c') ∧ ∀ᶠ i in l, C.Unbroken i w → 0 ≤ (C.tot i w).1 ∧ ∀ a u R G, C.StrandForm d P γ w x i a u R (ci i) G → ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((C.tot i w).1 + p.1 : ℝ) : WithTop ℝ) < R →
      C.rdB i a u y ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) (ci' i).1 (ci' i).2 p + G (C.tot i w + p) := by
  have h := C.exists_strand_behind hL [] hw hc hc' hci
  simpa only [List.append_nil, walkPt] using h

end FamConv

end SFT
