import SFT.Filler.SectionModify
import SFT.Filler.LinearDescent

/-!
# Gluing in the charts at the pairs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7.4, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9, Theorems 3.20 and 3.28.

The coretractions at an interface pair and at a nodal pair in one notation: `(ρ, α)` are the gluing parameters, `x_j` is an element at the pair `j` (`elSc`).

* `nk a σ X Y`: the glued map `β(s - R/2) X(s, t) + β(-(s - R/2)) (σ ∗ Y)(R - s, ϑ - t)`, `R = φ(|a|)`; `nk_eq`: it is `Z` if `X = Z` for `s ≤ R/2 + 1` and `σ ∗ Y = Z` for `s ≥ R/2 - 1`.
* `glE`, `shE`, `nkE`: the gluing parameter, the shift and the glued map of an element at a pair.
* `coE`: the coretraction with the average of `SFT.Building.PairCoretraction`; `liE`: the one of the splicing; `crE`: the splicing core, `π_a h = h` with the projections of the splicing.
* **`hlf_coE`**, **`hlf_liE`**, **`nkE_liE`**, **`liE_local`**, **`crE_liE`**, **`liE_eq_self_iff`**, **`crE_local`**; `isScSmooth_coE`, `isScSmooth_liE`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. Glued maps -/

section Glue

variable {β : ℝ → ℝ} {d N : ℕ}

/-- **The glued map** on the neck of length `R = φ(|a|)` with twist `ϑ`. -/
def nk (β : ℝ → ℝ) (a : ℂ) (σ : ℝ) (X Y : ℝ × ℝ → Tgt d) (p : ℝ × ℝ) : Tgt d :=
  β (p.1 - glLength a / 2) • X p + β (-(p.1 - glLength a / 2)) • tShift σ (Y (glLength a - p.1, glTwist a - p.2))

lemma nk_low (hβ : IsCutoff β) (a : ℂ) (σ : ℝ) (X Y : ℝ × ℝ → Tgt d) {p : ℝ × ℝ} (hp : p.1 ≤ glLength a / 2 - 1) : nk β a σ X Y p = X p := by
  rw [nk, hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]

lemma nk_up (hβ : IsCutoff β) (a : ℂ) (σ : ℝ) (X Y : ℝ × ℝ → Tgt d) {p : ℝ × ℝ} (hp : p.1 ≤ glLength a / 2 - 1) :
    nk β a σ X Y (glLength a - p.1, glTwist a - p.2) = tShift σ (Y p) := by
  rw [nk, hβ.zero_of_ge (by simp only; linarith), hβ.one_of_le _ (by simp only; linarith), one_smul, zero_smul, zero_add]
  simp only [sub_sub_cancel]

/-- **The glued map of two maps which agree on the overlap.** -/
lemma nk_eq (hβ : IsCutoff β) (a : ℂ) (σ : ℝ) (X Y : ℝ × ℝ → Tgt d) {p : ℝ × ℝ} {Z : Tgt d} (h1 : p.1 ≤ glLength a / 2 + 1 → X p = Z)
    (h2 : glLength a / 2 - 1 ≤ p.1 → tShift σ (Y (glLength a - p.1, glTwist a - p.2)) = Z) : nk β a σ X Y p = Z := by
  have h3 := hβ.symm (p.1 - glLength a / 2)
  rcases le_total p.1 (glLength a / 2 + 1) with h4 | h4
  · rcases le_total (glLength a / 2 - 1) p.1 with h5 | h5
    · rw [nk, h1 h4, h2 h5, ← add_smul, add_comm, h3, one_smul]
    · rw [nk_low hβ a σ X Y h5, h1 h4]
  · rw [nk, hβ.zero_of_ge (by linarith), hβ.one_of_le _ (by linarith), h2 (by linarith), one_smul, zero_smul, zero_add]

/-- The glued map depends only on the values at the two points. -/
lemma nk_congr {a : ℂ} {σ : ℝ} {X Y X' Y' : ℝ × ℝ → Tgt d} {p : ℝ × ℝ} (h1 : X p = X' p) (h2 : Y (glLength a - p.1, glTwist a - p.2) = Y' (glLength a - p.1, glTwist a - p.2)) :
    nk β a σ X Y p = nk β a σ X' Y' p := by rw [nk, nk, h1, h2]

lemma tShift_zero (w : Tgt d) : tShift 0 w = w := Prod.ext (add_zero _) rfl

end Glue

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  (Λ : PairLink D) {d : ℕ} (c : F ≃L[ℝ] RN d)

/-! ## 2. The choices at the interface pairs -/

lemma kk_ne (z : IfacePair B) : ((kOrb Λ c z).k : ℤ) ≠ 0 := (nonempty_linData (mem_kOrb Λ c z)).1

/-- The averaging coordinate near the orbit in the chart. -/
def kA (z : IfacePair B) : AveragingCoordinate (orbitLoop (mem_kOrb Λ c z)) := (nonempty_linData (mem_kOrb Λ c z)).2.choose

/-- The linear normalization of the phase. -/
def kB (z : IfacePair B) : PhaseNorm (orbitLoop (mem_kOrb Λ c z)) := (nonempty_linData (mem_kOrb Λ c z)).2.choose_spec.choose

/-- The radius. -/
def kε (z : IfacePair B) : ℝ := (nonempty_linData (mem_kOrb Λ c z)).2.choose_spec.choose_spec.choose

lemma kε_good (z : IfacePair B) : (kA Λ c z).GoodRadius (kε Λ c z) := (nonempty_linData (mem_kOrb Λ c z)).2.choose_spec.choose_spec.choose_spec.1

lemma kε_ph (z : IfacePair B) : PhaseRadius (contDiff_orbitLoop (mem_kOrb Λ c z)) (kB Λ c z) ((kOrb Λ c z).k : ℤ) (kε Λ c z) :=
  (nonempty_linData (mem_kOrb Λ c z)).2.choose_spec.choose_spec.choose_spec.2

/-! ## 3. The maps -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (ρ : Fin B.top → ℝ) (α : FloorNode B → ℂ)

/-- The gluing parameter. -/
def glE : ∀ j : Pr B, El Λ c j → ℂ
  | .inl z, x => parGl (perOf B z.1.1) (ρ (ifaceIdx hB z), x.1)
  | .inr e, _ => α e

/-- The shift between the floors. -/
def shE (hB : B.IsBuilding 3 (δ.δ 0).δ) (ρ : Fin B.top → ℝ) : Pr B → ℝ
  | .inl z => expProfile (ρ (ifaceIdx hB z))
  | .inr _ => 0

/-- **The glued map at a pair.** -/
def nkE (β : ℝ → ℝ) (j : Pr B) (x : El Λ c j) : ℝ × ℝ → Tgt d := nk β (glE Λ c ρ α j x) (shE hB ρ j) (hlf Λ c j false x) (hlf Λ c j true x)

/-- The open condition on the elements. -/
def dmE : ∀ j : Pr B, Set (El Λ c j)
  | .inl z => {x | ((ρ (ifaceIdx hB z), x.1), x.2) ∈ coreSmall d (kOrb Λ c z).δ (kOrb Λ c z).δ_pos.le (kOrb Λ c z).δ_mono (kOrb Λ c z).T (kε Λ c z)}
  | .inr e => {_x | ‖α e‖ < 1 / 4}

/-- **The coretraction with the average.** -/
def coE : ∀ j : Pr B, El Λ c j → El Λ c j
  | .inl z, x => ifCo (mem_kOrb Λ c z) hβ (kε_good Λ c z) (ρ (ifaceIdx hB z)) x.1 x.2
  | .inr e, x => nodeCo hβ (α e) x

/-- **The coretraction of the splicing.** -/
def liE : ∀ j : Pr B, El Λ c j → El Λ c j
  | .inl z, x => ifLin (mem_kOrb Λ c z) hβ (kB Λ c z) (kk_ne Λ c z) (ρ (ifaceIdx hB z)) x.1 x.2
  | .inr e, x => ndLin hβ (α e) x

/-- **The splicing core**: `π_a h = h`. -/
def crE : ∀ j : Pr B, El Λ c j → Prop
  | .inl z, x => ifProj (mem_kOrb Λ c z) hβ (kB Λ c z) (kk_ne Λ c z) (ρ (ifaceIdx hB z)) x.1 x.2 = x.2
  | .inr e, x => ndProj hβ (α e) 0 x.2 = x.2

lemma nkE_iface (z : IfacePair B) (x : El Λ c (.inl z)) (p : ℝ × ℝ) : nkE Λ c ρ α β (.inl z) x p = ifNeck β (kOrb Λ c z) (kLoop Λ c z) (ρ (ifaceIdx hB z)) x.1 x.2 p := rfl

lemma nkE_node (e : FloorNode B) (x : El Λ c (.inr e)) (p : ℝ × ℝ) : nkE Λ c ρ α β (.inr e) x p = nodeZ β (α e) x.1 x.2 p := by
  change _ + _ • tShift 0 _ = _
  rw [tShift_zero]; rfl

variable {Λ c ρ α}

lemma glE_iface_ne {z : IfacePair B} {x : El Λ c (.inl z)} (h : glE Λ c ρ α (.inl z) x ≠ 0) : ρ (ifaceIdx hB z) ≠ 0 := fun h0 => h (by
  change orbitGluing _ _ _ _ = 0; simp only [h0]; exact orbitGluing_zero _ _ _)

lemma glE_iface_ne' (hρ : ∀ m, 0 ≤ ρ m) {z : IfacePair B} {x : El Λ c (.inl z)} (hx : x ∈ dmE Λ c ρ α (.inl z)) (h : ρ (ifaceIdx hB z) ≠ 0) : glE Λ c ρ α (.inl z) x ≠ 0 :=
  (coreGl_adapted (kOrb Λ c z).T_pos ((hρ _).lt_of_ne' h) hx.1).1

lemma norm_glE {j : Pr B} {x : El Λ c j} (hx : x ∈ dmE Λ c ρ α j) : ‖glE Λ c ρ α j x‖ < 1 / 4 := by
  rcases j with z | e
  exacts [hx.1.2, hx]

lemma three_lt_glE {j : Pr B} {x : El Λ c j} (hx : x ∈ dmE Λ c ρ α j) (h : glE Λ c ρ α j x ≠ 0) : 3 < glLength (glE Λ c ρ α j x) / 2 := three_lt_half h (norm_glE hx)

/-- The gluing parameter depends only on the parameters. -/
lemma glE_congr {j : Pr B} {x x' : El Λ c j} (h : ∀ z, ∀ e : j = .inl z, (show El Λ c (.inl z) from e ▸ x').1 = (show El Λ c (.inl z) from e ▸ x).1) : glE Λ c ρ α j x' = glE Λ c ρ α j x := by
  rcases j with z | e
  · exact congrArg (fun q => parGl (perOf B z.1.1) (ρ (ifaceIdx hB z), q)) (h z rfl)
  · rfl

lemma glE_coE (j : Pr B) (x : El Λ c j) : glE Λ c ρ α j (coE Λ c hβ ρ α j x) = glE Λ c ρ α j x := by
  rcases j with z | e
  · exact parGl_ifCo (mem_kOrb Λ c z) hβ (kε_good Λ c z) _ _ _
  · rfl

lemma glE_liE (j : Pr B) (x : El Λ c j) : glE Λ c ρ α j (liE Λ c hβ ρ α j x) = glE Λ c ρ α j x := by
  rcases j with z | e
  · exact parGl_ifLin (mem_kOrb Λ c z) hβ (kB Λ c z) (kk_ne Λ c z) _ _ _
  · rfl

section Props

variable (hρ : ∀ m, 0 ≤ ρ m) {j : Pr B} {x : El Λ c j} (hx : x ∈ dmE Λ c ρ α j)
include hρ hx

/-- Without gluing the coretraction is the identity. -/
theorem coE_zero (h : glE Λ c ρ α j x = 0) : coE Λ c hβ ρ α j x = x := by
  rcases j with z | e
  · have h1 : ρ (ifaceIdx hB z) = 0 := by_contra fun h2 => glE_iface_ne' hρ hx h2 h
    change ifCo _ _ _ _ _ _ = _
    rw [h1, ifCo_zero]; rfl
  · exact (congrArg (fun a => nodeCo hβ a x) h).trans (nodeCo_zero hβ x)

/-- Without gluing the coretraction of the splicing is the identity. -/
theorem liE_zero (h : glE Λ c ρ α j x = 0) : liE Λ c hβ ρ α j x = x := by
  rcases j with z | e
  · have h1 : ρ (ifaceIdx hB z) = 0 := by_contra fun h2 => glE_iface_ne' hρ hx h2 h
    change ifLin _ _ _ _ _ _ _ = _
    rw [h1, ifLin_zero _ _ _ (kε_ph Λ c z)]; rfl
  · exact (congrArg (fun a => ndLin hβ a x) h).trans (ndLin_zero hβ x)

/-- **The halves of the image are the glued map for `s ≤ R/2 + 1`.** -/
theorem hlf_coE (h : glE Λ c ρ α j x ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (glE Λ c ρ α j x) / 2 + 1) :
    hlf Λ c j false (coE Λ c hβ ρ α j x) p = nkE Λ c ρ α β j x p ∧
      tShift (shE hB ρ j) (hlf Λ c j true (coE Λ c hβ ρ α j x) p) = nkE Λ c ρ α β j x (glLength (glE Λ c ρ α j x) - p.1, glTwist (glE Λ c ρ α j x) - p.2) := by
  rcases j with z | e
  · have hr := (hρ _).lt_of_ne' (glE_iface_ne h)
    exact ⟨ifX_ifCo (mem_kOrb Λ c z) hβ (kε_good Λ c z) hr hx.1 x.2 hp hp', ifY_ifCo (mem_kOrb Λ c z) hβ (kε_good Λ c z) hr hx.1 x.2 hp hp'⟩
  · rw [nkE_node, nkE_node]
    refine ⟨nodeX_nodeCo hβ h hx x.1 x.2 hp hp', ?_⟩
    change tShift 0 _ = _
    rw [tShift_zero]
    exact nodeY_nodeCo hβ h hx x.1 x.2 hp hp'

/-- **The halves of the image under the coretraction of the splicing are the old ones for `s ≤ R/2 - 1`.** -/
theorem hlf_liE (h : glE Λ c ρ α j x ≠ 0) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (glE Λ c ρ α j x) / 2 - 1) :
    hlf Λ c j b (liE Λ c hβ ρ α j x) p = hlf Λ c j b x p := by
  rcases j with z | e
  · have hr := (hρ _).lt_of_ne' (glE_iface_ne h)
    cases b
    · exact ifX_ifLin (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (kε_ph Λ c z) hr hx hp hp'
    · exact ifY_ifLin (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (kε_ph Λ c z) hr hx hp hp'
  · cases b
    · exact nodeX_ndLin hβ h hx x.1 x.2 hp hp'
    · exact nodeY_ndLin hβ h hx x.1 x.2 hp hp'

/-- **The glued map does not change.** -/
theorem nkE_liE (h : glE Λ c ρ α j x ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (glE Λ c ρ α j x)) : nkE Λ c ρ α β j (liE Λ c hβ ρ α j x) p = nkE Λ c ρ α β j x p := by
  rcases j with z | e
  · exact ifNeck_ifLin (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (kε_ph Λ c z) ((hρ _).lt_of_ne' (glE_iface_ne h)) hx hp hp'
  · rw [nkE_node, nkE_node]; exact nodeZ_ndLin hβ h hx x.1 x.2 hp hp'

/-- **Two elements with the same glued map for `s₁ ≤ s ≤ R - s₁`** have images under the coretraction of the splicing which agree for `s ≥ s₁`. -/
theorem liE_local {x' : El Λ c j} (hx' : x' ∈ dmE Λ c ρ α j) (h : glE Λ c ρ α j x ≠ 0) (ha : glE Λ c ρ α j x' = glE Λ c ρ α j x) {s₁ : ℝ} (hs0 : 0 ≤ s₁)
    (hs : s₁ ≤ glLength (glE Λ c ρ α j x) / 2 - 1) (e : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → p.1 ≤ glLength (glE Λ c ρ α j x) - s₁ → nkE Λ c ρ α β j x p = nkE Λ c ρ α β j x' p) :
    (∀ z, ∀ e : j = .inl z, RotPar (covOf B z.1.1 : ℤ) 0 0 (show El Λ c (.inl z) from e ▸ liE Λ c hβ ρ α j x).1 (show El Λ c (.inl z) from e ▸ liE Λ c hβ ρ α j x').1) ∧
      ∀ b, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → hlf Λ c j b (liE Λ c hβ ρ α j x') p = hlf Λ c j b (liE Λ c hβ ρ α j x) p := by
  rcases j with z | e'
  · obtain ⟨h1, h2⟩ := ifLin_local (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (kε_ph Λ c z) ((hρ _).lt_of_ne' (glE_iface_ne h)) hx hx' ha hs0 hs e
    exact ⟨fun z' e => by obtain rfl := Sum.inl.inj e; exact h1, fun b p hp => by cases b; exacts [(h2 p hp).1, (h2 p hp).2]⟩
  · obtain ⟨-, h2⟩ := ndLin_local hβ h hx (b := x.1) (h := x.2) (b' := x'.1) (h' := x'.2) hs0 hs fun p hp hp' => by
      have := e p hp hp'; rwa [nkE_node, nkE_node] at this
    exact ⟨fun z' e => by simp at e, fun b p hp => by cases b; exacts [(h2 p hp).1, (h2 p hp).2]⟩

/-- **The image lies in the splicing core.** -/
theorem crE_liE : crE Λ c hβ ρ α j (liE Λ c hβ ρ α j x) := by
  rcases j with z | e
  · exact ifProj_ifLin (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (kε_ph Λ c z) hx (hρ _)
  · exact ndProj_idem hβ hx x.2

/-- **The fixed points are the splicing core.** -/
theorem liE_eq_self_iff : liE Λ c hβ ρ α j x = x ↔ crE Λ c hβ ρ α j x := by
  rcases j with z | e
  · exact ifLin_eq_self_iff (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (kε_ph Λ c z) hx (hρ _)
  · exact ndLin_eq_self_iff hβ hx x.1 x.2

end Props

/-- The value at the node is the limit of the maps on the half cylinders. -/
lemma node_lim {e : FloorNode B} (x : El Λ c (.inr e)) : Tendsto (fun s : ℝ => hlf Λ c (.inr e) false x (s, 0)) atTop (𝓝 x.1) := by
  have h1 : Tendsto (fun s : Ici (0 : ℝ) => valP x.2 (s, ((0 : ℝ) : S¹))) atTop (𝓝 0) := tendsto_zero_of_mem (δ.wt_pos none) (valP_mem x.2) _ tendsto_abs_Ici
  have h2 : Tendsto (fun s : ℝ => (clampP s : Ici (0 : ℝ))) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b.1] with s hs; exact Subtype.coe_le_coe.1 (hs.trans (le_max_left _ _))
  have h3 := (tendsto_const_nhds (x := x.1)).add (h1.comp h2)
  rw [add_zero] at h3
  exact h3

/-- **The splicing core depends only on the element for `s ≥ s₁`** and the parameters. -/
theorem crE_local (hρ : ∀ m, 0 ≤ ρ m) {j : Pr B} {x x' : El Λ c j} (hx' : x' ∈ dmE Λ c ρ α j) (hp : ∀ z, ∀ e : j = .inl z, (show El Λ c (.inl z) from e ▸ x').1 = (show El Λ c (.inl z) from e ▸ x).1)
    {s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs : glE Λ c ρ α j x ≠ 0 → s₁ ≤ glLength (glE Λ c ρ α j x) / 2 - 1) (e : ∀ b, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → hlf Λ c j b x' p = hlf Λ c j b x p)
    (h1 : crE Λ c hβ ρ α j x) : crE Λ c hβ ρ α j x' := by
  have hg : glE Λ c ρ α j x' = glE Λ c ρ α j x := glE_congr hp
  rcases j with z | e'
  · have hs2 : ρ (ifaceIdx hB z) ≠ 0 → _ := fun h2 => hs (hg ▸ glE_iface_ne' (α := α) hρ hx' h2)
    obtain ⟨P, h⟩ := x
    obtain ⟨P', h'⟩ := x'
    obtain rfl : P' = P := hp z rfl
    exact ifProj_local (mem_kOrb Λ c z) hβ (kk_ne Λ c z) (hρ _) hx'.1 hs2 h1 fun p hp => ⟨e false p hp, e true p hp⟩
  · have h2 : x'.1 = x.1 := tendsto_nhds_unique (node_lim x') ((node_lim x).congr' (by
      filter_upwards [eventually_ge_atTop s₁] with s hs; exact (e false (s, 0) hs).symm))
    refine ndProj_local hβ hx' x.2 hs0 hs h1 fun p hp => ⟨?_, ?_⟩
    · have := e false p hp
      change x'.1 + _ = x.1 + _ at this
      rw [h2] at this; exact add_left_cancel this
    · have := e true p hp
      change x'.1 + _ = x.1 + _ at this
      rw [h2] at this; exact add_left_cancel this

/-! ## 4. Smoothness -/

section Smooth

/-- A pair of maps into finite dimensional spaces. -/
lemma scPair_const {G : ScBanach} {U : Set (G 0)} (hU : IsScDomain G U) {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : G 0 → V} {g : G 0 → W} (hf : IsScSmooth (E := G) (F := ScBanach.const V) U f) (hg : IsScSmooth (E := G) (F := ScBanach.const W) U g) :
    IsScSmooth (E := G) (F := ScBanach.const (V × W)) U fun x => (f x, g x) := by
  have h1 := isScSmooth_contDiff_comp hU hf (g := fun v : V => (v, (0 : W))) (contDiff_id.prodMk contDiff_const)
  have h2 := isScSmooth_contDiff_comp hU hg (g := fun w : W => ((0 : V), w)) (contDiff_const.prodMk contDiff_id)
  exact (h1.add hU h2).congr hU fun x _ => by simp

variable (Λ c) in
/-- The parameter and an element at an interface pair, as an element of the domain of the coretractions. -/
lemma isScSmooth_coreIn {G : ScBanach} {U : Set (G 0)} (z : IfacePair B) (hU : IsScDomain G U) {ρ : G 0 → Fin B.top → ℝ} (hρ : IsScSmooth (E := G) (F := ScBanach.const (Fin B.top → ℝ)) U ρ)
    {x : G 0 → El Λ c (.inl z)} (hx : IsScSmooth (E := G) (F := elSc Λ c (.inl z)) U x) :
    IsScSmooth (E := G) (F := coreSc d (kOrb Λ c z).δ (kOrb Λ c z).δ_pos.le (kOrb Λ c z).δ_mono) U fun g => ((ρ g (ifaceIdx hB z), (x g).1), (x g).2) :=
  IsScSmooth.scPair (F := ScBanach.const (ℝ × W4)) hU (scPair_const hU (isScSmooth_contDiff_comp hU hρ (g := fun q : Fin B.top → ℝ => q (ifaceIdx hB z)) (contDiff_apply _ _ _)) (isScSmooth_parE z hU hx))
    (IsScSmooth.comp hU (isScDomain_univ _) ((sndSc _ _).isScSmooth (isScDomain_univ (elSc Λ c (.inl z)))) hx (mapsTo_univ _ _))

variable (Λ c) in
/-- The element without the parameter. -/
lemma isScSmooth_coreOut {G : ScBanach} {U : Set (G 0)} (z : IfacePair B) (hU : IsScDomain G U) {y : G 0 → (coreSc d (kOrb Λ c z).δ (kOrb Λ c z).δ_pos.le (kOrb Λ c z).δ_mono) 0}
    (hy : IsScSmooth U y) : IsScSmooth (E := G) (F := elSc Λ c (.inl z)) U fun g => (((y g).1.2, (y g).2) : El Λ c (.inl z)) := by
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb Λ c z))).isScSmooth (isScDomain_univ _)) hy (mapsTo_univ _ _)
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb Λ c z))).isScSmooth (isScDomain_univ _)) hy (mapsTo_univ _ _)
  exact IsScSmooth.scPair (F := ScBanach.const W4) hU (isScSmooth_contDiff_comp hU h1 (g := fun q : ℝ × W4 => q.2) contDiff_snd) h2

variable {G : ScBanach} {U : Set (G 0)} (hU : IsScDomain G U) {ρ : G 0 → Fin B.top → ℝ} {α : G 0 → FloorNode B → ℂ} (hρ : IsScSmooth (E := G) (F := ScBanach.const (Fin B.top → ℝ)) U ρ)
  (hα : IsScSmooth (E := G) (F := ScBanach.const (FloorNode B → ℂ)) U α) {j : Pr B} {x : G 0 → El Λ c j} (hx : IsScSmooth (E := G) (F := elSc Λ c j) U x) (hd : ∀ g ∈ U, x g ∈ dmE Λ c (ρ g) (α g) j)
include hU hρ hα hx hd

/-- **The coretraction with the average is sc-smooth**, `(ρ, α) = 0` included. -/
theorem isScSmooth_coE : IsScSmooth (E := G) (F := elSc Λ c j) U fun g => coE Λ c hβ (ρ g) (α g) j (x g) := by
  rcases j with z | e
  · have h1 := isScSmooth_coreIn Λ c z hU hρ hx
    have h2 := IsScSmooth.comp hU (Orbit.isScDomain_of_isOpen (isOpen_coreSmall _ _)) ((isScSmooth_coreMap hβ (contDiff_orbitLoop (mem_kOrb Λ c z)) (kε_good Λ c z) (kOrb Λ c z).k ((kOrb Λ c z).δ_pos) (kOrb Λ c z).T).of_subset
      (Orbit.isScDomain_of_isOpen (isOpen_coreSmall _ _)) fun _ h => h.1) h1 hd
    exact isScSmooth_coreOut Λ c z hU h2
  · exact isScSmooth_nodeCo hβ (δ.wt_pos _) hU (isScSmooth_contDiff_comp hU hα (g := fun a : FloorNode B → ℂ => a e) (contDiff_apply _ _ _)) hx hd

/-- **The coretraction of the splicing is sc-smooth**, `(ρ, α) = 0` included. -/
theorem isScSmooth_liE : IsScSmooth (E := G) (F := elSc Λ c j) U fun g => liE Λ c hβ (ρ g) (α g) j (x g) := by
  rcases j with z | e
  · have h1 := isScSmooth_coreIn Λ c z hU hρ hx
    have h2 := IsScSmooth.comp hU (Orbit.isScDomain_of_isOpen (isOpen_coreSmall _ _)) (isScSmooth_linMap hβ (contDiff_orbitLoop (mem_kOrb Λ c z)) (kk_ne Λ c z) (kε_ph Λ c z) (kOrb Λ c z).δ_pos) h1 hd
    exact isScSmooth_coreOut Λ c z hU h2
  · exact isScSmooth_ndLin hβ (δ.wt_pos _) hU (isScSmooth_contDiff_comp hU hα (g := fun a : FloorNode B → ℂ => a e) (contDiff_apply _ _ _)) hx hd

end Smooth

end SFT.Filler
