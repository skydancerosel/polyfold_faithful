import SFT.Building.InterleaveStrand
import SFT.Building.InterleaveTails
import SFT.Building.PiecesConverge
import SFT.Orbit.StraightenVary

/-!
# Interleaving: the data of an interface pair which lies on a long neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

A glued interface pair is a part of a long neck of length `R_i`, on which the map is a trivial cylinder up to the remainder `glRem` of the long neck.  Then the map has the coordinates `(r_i, P_i, h_i)` of our charts at this
interface pair, and `h_i` converges: to the remainder of the long neck at an end which the two necks have in common, and to `0` at an end far from the ends of the long neck.

* `exists_ifaceVal_of_low`: the statement for functions on the discs;
* **`FamConv.hasIface_of_low`**: the statement for a map on the glued surfaces, `FamConv.HasIface`.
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

section Half

variable {N : ℕ} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι}

lemma glRem_int {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (β : ℝ → ℝ) (R ϑ : ℝ) (j : ℤ) (hx hy : (posSc N δ h0 hmono) 0) (q : ℝ × ℝ) : glRem β R (ϑ + j) hx hy q = glRem β R ϑ hx hy q := by
  unfold glRem
  rw [show (R - q.1, ϑ + j - q.2) = ((R - q.1, ϑ - q.2).1, (R - q.1, ϑ - q.2).2 + (j : ℝ)) from Prod.ext rfl (by simp only []; ring), upP_add_int]

lemma norm_expPolar_eq_one (p : ℝ × ℝ) : ‖expPolar p‖ = 1 ↔ p.1 = 0 := by
  rw [GWMemoir.norm_expPolar, Real.exp_eq_one_iff]
  simp [Real.pi_ne_zero]

lemma halfP_zero_val {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (p : HalfP) : halfP (0 : (posSc N δ h0 hmono) 0) p = 0 := by
  have h := halfP_add (0 : (posSc N δ h0 hmono) 0) 0 p
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- **Coordinates of a neck which is a part of a longer neck.** On the neck of length `ℓ_i`, given by `(r_i, P_i)`, the function `vx` is a trivial cylinder up to the remainder of a neck of length `R_i`, of which our neck is the part from
`L_i` to `L_i + ℓ_i`. At each end either the distance to the end of the long neck tends to `∞`, and the limit `h₀` is `0` there, or the two ends are equal, and `h₀` is the limit of the remainder of the long neck. -/
theorem exists_ifaceVal_of_low (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {vx vy : ι → ℂ → Tgt N}
    {h₀ : (WeightedOrbit.sc o) 0} (hr0 : ∀ᶠ i in l, 0 < r i) (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀))
    (rev : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (parGl o.T (r i, P i)) →
      vx i (expPolar p) = tShift (expProfile (r i)) (vy i (expPolar (glLength (parGl o.T (r i, P i)) - p.1, glTwist (parGl o.T (r i, P i)) - p.2))))
    {ax ay : ι → (posSc N o.δ o.δ_pos.le o.δ_mono) 0} {ax₀ ay₀ : (posSc N o.δ o.δ_pos.le o.δ_mono) 0} (tx : Tendsto ax l (𝓝 ax₀)) (ty : Tendsto ay l (𝓝 ay₀)) {R ϑ L a : ι → ℝ}
    (h0L : ∀ᶠ i in l, 0 ≤ L i) (hle : ∀ᶠ i in l, L i + glLength (parGl o.T (r i, P i)) ≤ R i)
    (hlow : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < glLength (parGl o.T (r i, P i)) → vx i (expPolar p) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + glRem β (R i) (ϑ i) (ax i) (ay i) (L i + p.1, a i + p.2))
    (lo : (Tendsto L l atTop ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → valP h₀ (upP p) = 0) ∨ ((∀ᶠ i in l, L i = 0 ∧ a i = 0) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → valP h₀ (upP p) = halfP ax₀ (upP p)))
    (hi : (Tendsto (fun i => R i - L i - glLength (parGl o.T (r i, P i))) l atTop ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → valN h₀ (dnP p) = 0) ∨
      ((∀ᶠ i in l, R i - L i - glLength (parGl o.T (r i, P i)) = 0 ∧ ϑ i - a i - glTwist (parGl o.T (r i, P i)) = 0) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → valN h₀ (dnP p) = halfP ay₀ (upP p))) :
    ∃ h : ι → (WeightedOrbit.sc o) 0, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, IsIfaceVal β o γ₀ (r i) (P i) (h i) (vx i) (vy i) := by
  classical
  set ℓ : ι → ℝ := fun i => glLength (parGl o.T (r i, P i)) with hℓdef
  set t : ι → ℝ := fun i => glTwist (parGl o.T (r i, P i)) with htdef
  have hℓ : Tendsto ℓ l atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_neck (l := l) o hr hP b, hr0] with i h1 h2 using (h1.2 h2).le
  -- the lower end
  obtain ⟨g, g1, g2⟩ : ∃ g : ι → (posSc N o.δ o.δ_pos.le o.δ_mono) 0, Tendsto g l (𝓝 fun c => (h₀ c).1) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      halfP (g i) (upP p) = splitCut β (p.1 - ℓ i / 2) • glRem β (R i) (ϑ i) (ax i) (ay i) (L i + p.1, a i + p.2) := by
    rcases lo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e : (fun c => (h₀ c).1 : (posSc N o.δ o.δ_pos.le o.δ_mono) 0) = 0 := halfP_injective (funext fun z => by
        obtain ⟨p, hp, rfl, -⟩ := exists_upP z
        exact (h2 p hp).trans (halfP_zero_val _).symm)
      rw [e]
      exact exists_subneck_tail hβ tx ty ϑ a h0L hle hℓ h1
    · have e : (fun c => (h₀ c).1 : (posSc N o.δ o.δ_pos.le o.δ_mono) 0) = ax₀ := halfP_injective (funext fun z => by
        obtain ⟨p, hp, rfl, -⟩ := exists_upP z
        exact h2 p hp)
      rw [e]
      exact exists_subneck_first hβ tx ty ϑ a h0L hle hℓ (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2)
  -- the upper end
  obtain ⟨g', g1', g2'⟩ : ∃ g : ι → (negSc N o.δ o.δ_pos.le o.δ_mono) 0, Tendsto g l (𝓝 fun c => (h₀ c).2) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      halfN (g i) (dnP p) = splitCut β (p.1 - ℓ i / 2) • glRem β (R i) (ϑ i) (ay i) (ax i) (R i - L i - ℓ i + p.1, ϑ i - a i - t i + p.2) := by
    have b1 : ∀ᶠ i in l, 0 ≤ R i - L i - ℓ i := hle.mono fun i h => by simp only [hℓdef]; linarith
    have b2 : ∀ᶠ i in l, R i - L i - ℓ i + ℓ i ≤ R i := h0L.mono fun i h => by linarith
    have fin : ∀ {q : ι → (posSc N o.δ o.δ_pos.le o.δ_mono) 0} {q₀ : (posSc N o.δ o.δ_pos.le o.δ_mono) 0}, Tendsto q l (𝓝 q₀) → (∀ p : ℝ × ℝ, 0 ≤ p.1 → valN h₀ (dnP p) = halfP q₀ (upP p)) →
        ∃ g : ι → (negSc N o.δ o.δ_pos.le o.δ_mono) 0, Tendsto g l (𝓝 fun c => (h₀ c).2) ∧ ∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfN (g i) (dnP p) = halfP (q i) (upP p) := fun {q q₀} hq h2 => by
      obtain ⟨g, g₀, c1, c2, c3⟩ := exists_tendsto_neg hq
      have e : (fun c => (h₀ c).2 : (negSc N o.δ o.δ_pos.le o.δ_mono) 0) = g₀ := halfN_injective (funext fun z => by
        obtain ⟨p, hp, rfl, -⟩ := exists_dnP z
        rw [c3 p hp]; exact h2 p hp)
      rw [e]; exact ⟨g, c1, c2⟩
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨q, q1, q2⟩ := exists_subneck_tail hβ ty tx ϑ (fun i => ϑ i - a i - t i) b1 b2 hℓ h1
      obtain ⟨g, c1, c2⟩ := fin q1 fun p hp => (h2 p hp).trans (halfP_zero_val _).symm
      exact ⟨g, c1, q2.mono fun i h p hp => (c2 i p hp).trans (h p hp)⟩
    · obtain ⟨q, q1, q2⟩ := exists_subneck_first hβ ty tx ϑ (fun i => ϑ i - a i - t i) b1 b2 hℓ (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2)
      obtain ⟨g, c1, c2⟩ := fin q1 h2
      exact ⟨g, c1, q2.mono fun i h p hp => (c2 i p hp).trans (h p hp)⟩
  -- on the circle `s = 0` of the upper end the value of `vy` is not used
  let F : ι → ℝ × ℝ → Tgt N := fun i p => stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) p + glRem β (R i) (ϑ i) (ay i) (ax i) (R i - L i - ℓ i + p.1, ϑ i - a i - t i + p.2)
  let vy' : ι → ℂ → Tgt N := fun i ζ => if ‖ζ‖ = 1 then F i (logP ζ) else vy i ζ
  have hF : ∀ i p, F i (logP (expPolar p)) = F i p := fun i p => by
    obtain ⟨j, hj⟩ := exists_logP_expPolar p
    have e1 : ∀ q : ℝ × ℝ, stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) (q.1, q.2 + j) = stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) q := fun q => by
      rw [show (q.1, q.2 + (j : ℝ)) = ((0 : ℝ), (j : ℝ)) + q from Prod.ext (zero_add _).symm (add_comm _ _), stdEnd_add]
      have h := stdEnd_int (γ₀ := γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) (-(o.k : ℤ) * j) q
      rw [← h, mul_zero, add_zero]; congr 1
      push_cast; ring
    have e2 : ∀ q : ℝ × ℝ, glRem β (R i) (ϑ i) (ay i) (ax i) (R i - L i - ℓ i + q.1, ϑ i - a i - t i + (q.2 + j)) = glRem β (R i) (ϑ i) (ay i) (ax i) (R i - L i - ℓ i + q.1, ϑ i - a i - t i + q.2) := fun q => by
      unfold glRem
      have k1 := upP_add_int (R i - L i - ℓ i + q.1, ϑ i - a i - t i + q.2) j
      have k2 := upP_add_int (R i - (R i - L i - ℓ i + q.1), ϑ i - (ϑ i - a i - t i + (q.2 + j))) j
      simp only [] at k1 k2
      rw [← add_assoc, k1]
      rw [← add_assoc] at k2
      rw [← k2]
      congr 4
      exact Prod.ext rfl (by simp only []; ring)
    rw [hj]
    simp only [F]
    rw [e1, e2]
  obtain ⟨h, h1, h2⟩ := exists_ifaceVal_of_cut hβ (vx := vx) (vy := vy') (hr0.mono fun _ h => h.le) hr hP (by
      filter_upwards [rev] with i h _ p hp hp'
      rw [h p hp hp']
      have h3 : ‖expPolar (glLength (parGl o.T (r i, P i)) - p.1, glTwist (parGl o.T (r i, P i)) - p.2)‖ ≠ 1 := by
        rw [Ne, norm_expPolar_eq_one]
        exact (sub_pos.2 hp').ne'
      simp only [vy', if_neg h3]) g1 (by
      filter_upwards [g2, hr0, hlow, hℓ.eventually_gt_atTop 4] with i a1 a2 a3 a4 p hp
      rw [a1 p hp, halfCut, if_pos a2]
      split_ifs with h
      · rw [lowRem, a3 p hp (by change p.1 < ℓ i; linarith), add_sub_cancel_left]
      · rw [splitCut_zero hβ (by linarith), zero_smul]) g1' (by
      filter_upwards [g2', hr0, hlow, hℓ.eventually_gt_atTop 4, rev, eventually_neck (l := l) o hr hP 0] with i a1 a2 a3 a4 a5 a6 p hp
      rw [a1 p hp, halfCut, if_pos a2]
      split_ifs with h
      · congr 1
        have h4 : p.1 < ℓ i := by linarith
        rcases hp.eq_or_lt with h3 | h3
        · have h5 : ‖expPolar p‖ = 1 := (norm_expPolar_eq_one p).2 h3.symm
          rw [upRem]
          simp only [vy', if_pos h5]
          rw [hF, add_sub_cancel_left]
        · have h5 : ‖expPolar p‖ ≠ 1 := fun h => h3.ne' ((norm_expPolar_eq_one p).1 h)
          have h6 := a5 (ℓ i - p.1, t i - p.2) (by change 0 < ℓ i - p.1; linarith) (by change ℓ i - p.1 < ℓ i; linarith)
          have h7 := a3 (ℓ i - p.1, t i - p.2) (by change 0 ≤ ℓ i - p.1; linarith) (by change ℓ i - p.1 < ℓ i; linarith)
          have e1 : ((ℓ i - (ℓ i - p.1, t i - p.2).1, t i - (ℓ i - p.1, t i - p.2).2) : ℝ × ℝ) = p := Prod.ext (by simp) (by simp)
          change _ = tShift _ (vy i (expPolar (ℓ i - (ℓ i - p.1, t i - p.2).1, t i - (ℓ i - p.1, t i - p.2).2))) at h6
          rw [e1] at h6
          have h8 := low_of_up (γ₀ := γ₀) (p := (ℓ i - p.1, t i - p.2)) (P := P i) (vx := vx i (expPolar (ℓ i - p.1, t i - p.2))) (vy := vy i (expPolar p)) (w := upRem γ₀ o (P i) (vy i) p) a2 a6.1 h6 (by
            change _ = stdEnd _ _ _ _ _ (ℓ i - (ℓ i - p.1, t i - p.2).1, t i - (ℓ i - p.1, t i - p.2).2) + _
            rw [e1, upRem, add_sub_cancel])
          have h9 := add_left_cancel (h7.symm.trans h8)
          have e2 : upRem γ₀ o (P i) (vy' i) p = upRem γ₀ o (P i) (vy i) p := by simp only [upRem, vy', if_neg h5]
          rw [e2, ← h9, ← glRem_rev β (R i) (ϑ i) (ax i) (ay i)]
          congr 1
          exact Prod.ext (by simp only []; ring) (by simp only []; ring)
      · rw [splitCut_zero hβ (by linarith), zero_smul])
  refine ⟨h, h1, ?_⟩
  filter_upwards [h2, hr0, rev] with i a1 a2 a3
  exact ⟨fun h => absurd h a2.ne', a1.neck, fun _ => a3⟩

end Half

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}
  {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0}

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {P : orbits H}

/-- **The maps `(a_i, u_i)` on the glued surfaces of `C` have coordinates at the interface pair `z`**, which converge to those of `v₀`, with the gluing constants of `C`. -/
def HasIface (C : FamConv 𝓕 L β v₀ l αs) (a₂ : ∀ i, (C.srf i).S → ℝ) (u₂ : ∀ i, (C.srf i).S → Q) (z : IfacePair B) : Prop :=
  ∃ (P : ι → W4) (h : ι → (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0), Tendsto P l (𝓝 ((ZSp.par v₀).1 z)) ∧ Tendsto h l (𝓝 (ifaceH 𝓕.𝔅 L hB z v₀)) ∧ ∀ᶠ i in l,
    (∃ j : ℤ, (P i).2.2.2 = ((C.P i).1 z).2.2.2 + j) ∧ parGl (perOf B z.1.1) (C.rr z i, P i) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z) ∧
    IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (C.r i (ifaceIdx hB z)) (P i) (h i) (fun ζ => C.rdH i (C.r i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.1).symm ζ)) (fun ζ => C.rdH i (C.r i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.2).symm ζ))

/-- **The coordinates of a map at an interface pair on a long neck.** -/
theorem hasIface_of_low (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) {a₂ : ∀ i, (C.srf i).S → ℝ} {u₂ : ∀ i, (C.srf i).S → Q} (z : IfacePair B) (hP : B.orbit z.1.1 = some P) (hr0 : ∀ᶠ i in l, 0 < C.rr z i)
    {ci : ι → ℝ × ℝ} (hci : Tendsto ci l (𝓝 (cst v₀ true z)))
    {ax ay : ι → (posSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0} {ax₀ ay₀ : (posSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0} (tx : Tendsto ax l (𝓝 ax₀)) (ty : Tendsto ay l (𝓝 ay₀)) {R ϑ A a : ι → ℝ}
    (hlow : ∀ᶠ i in l, 0 ≤ A i ∧ A i + C.len z i ≤ R i ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < C.len z i →
      C.rdB i (a₂ i) (u₂ i) z.1.1 ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) p) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) P.1.T P.1.k (ci i).1 (ci i).2 p + glRem β (R i) (ϑ i) (ax i) (ay i) (A i + p.1, a i + p.2))
    (lo : (Tendsto A l atTop ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ true z p = 0) ∨ ((∀ᶠ i in l, A i = 0 ∧ a i = 0) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ true z p = halfP ax₀ (upP p)))
    (hi : (Tendsto (fun i => R i - A i - C.len z i) l atTop ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ false z p = 0) ∨
      ((∀ᶠ i in l, R i - A i - C.len z i = 0 ∧ ϑ i - a i - C.twi z i = 0) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ false z p = halfP ay₀ (upP p))) :
    C.HasIface a₂ u₂ z := by
  let P₂ : ι → W4 := fun i => ((ci i).1, (ci i).1 + (((C.P i).1 z).2.1 - ((C.P i).1 z).1), (ci i).2, ((C.P i).1 z).2.2.2)
  have e0 : ∀ i, parGl (perOf B z.1.1) (C.rr z i, P₂ i) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z) := fun i => by
    unfold parGl
    simp only [P₂, add_sub_cancel_left]
  have e1 : ∀ i, glLength (parGl (ifaceOrb δ L hB z).T (C.rr z i, P₂ i)) = C.len z i := fun i => congrArg glLength (e0 i)
  have e2 : ∀ i, glTwist (parGl (ifaceOrb δ L hB z).T (C.rr z i, P₂ i)) = C.twi z i := fun i => congrArg glTwist (e0 i)
  have hP₂ : Tendsto P₂ l (𝓝 ((ZSp.par v₀).1 z)) := by
    have h1 := C.parI_lim z
    have h2 := hci.prodMk_nhds h1
    have h3 : Continuous fun q : (ℝ × ℝ) × W4 => ((q.1.1, q.1.1 + (q.2.2.1 - q.2.1), q.1.2, q.2.2.2.2) : W4) := by fun_prop
    have h4 := (h3.tendsto _).comp h2
    have e : ((cst v₀ true z).1, (cst v₀ true z).1 + (((ZSp.par v₀).1 z).2.1 - ((ZSp.par v₀).1 z).1), (cst v₀ true z).2, ((ZSp.par v₀).1 z).2.2.2) = (ZSp.par v₀).1 z := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change ((ZSp.par v₀).1 z).1 + (((ZSp.par v₀).1 z).2.1 - ((ZSp.par v₀).1 z).1) = _
      ring
    rw [← e]; exact h4
  have hT : (ifaceOrb δ L hB z).T = P.1.T := perOf_of hP
  have hk : (ifaceOrb δ L hB z).k = P.1.k := covOf_of hP
  have hf : ∀ (d : Bool) {p : ℝ × ℝ}, 0 ≤ p.1 → flo hB ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p) = flo hB (src d z) := fun d p hp => flo_polar 𝓕.𝔅 hB (src_mem_pts d z) hp
  obtain ⟨h, h1, h2⟩ := exists_ifaceVal_of_low hβ (o := ifaceOrb δ L hB z) (γ₀ := L.emb ∘ L.γ z.1.1) (r := C.rr z) (P := P₂) (h₀ := ifaceH 𝓕.𝔅 L hB z v₀) (vx := fun i ζ => C.rdH i (C.r i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.1).symm ζ))
    (vy := fun i ζ => C.rdH i (C.r i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.2).symm ζ)) (ax := ax) (ay := ay) (R := R) (ϑ := ϑ) (L := A) (a := a) hr0 (C.rr_lim z) hP₂ (by
      filter_upwards [C.eventually_goodDom C.strFix_empty, hr0] with i G h3 p hp hp'
      rw [e1, e2]
      rw [e1] at hp'
      have h4 := G.pr_same true z h3 hp hp'
      have h5 := C.rdB_pr (x := z.1.1) (x' := z.1.2) (a := a₂ i) (u := u₂ i) h4
      have h6 := (gluedShift_succ (r := C.r i) (ifaceIdx hB z)).2 h3.ne'
      rw [show (ifaceIdx hB z).succ = flo hB z.1.2 from Fin.ext z.2.2.symm, show (ifaceIdx hB z).castSucc = flo hB z.1.1 from Fin.ext rfl] at h6
      rw [h6, add_sub_cancel_left] at h5
      exact (C.rdB_eq (hf true hp.le)).symm.trans (h5.trans (congrArg _ (C.rdB_eq (hf false (p := (C.len z i, C.twi z i) - p) (by change 0 ≤ C.len z i - p.1; linarith)))))) tx ty (hlow.mono fun _ h => h.1)
    (hlow.mono fun i h => by rw [e1]; exact h.2.1) (hlow.mono fun i h p hp hp' => by
      rw [e1] at hp'
      rw [hT, hk]
      exact (C.rdB_eq (hf true hp)).symm.trans (h.2.2 p hp hp')) lo (by simp only [e1, e2]; exact hi)
  exact ⟨P₂, h, hP₂, h1, h2.mono fun i h => ⟨⟨0, by simp [P₂]⟩, e0 i, h⟩⟩

end FamConv

end SFT
