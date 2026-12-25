import SFT.Filler.SectionPairs
import SFT.Filler.SectionConstraints

/-!
# The glued maps of the sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7.4, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorems 3.20 and 3.28.

* `tn`: the glued map of an element `(r, a, ũ)` on the neck of a pair, in `ℝ × ℝᴺ`. `glueAt_pair`: the glued map in the disc is a shift of it; `mapOf_tau_half`: the values of `τ(r, a, ũ)` for `s ≤ R/2 + 1`.
* `kv`: the map `(t, w) ↦ (t, κ_j⁻¹(w))`. **`SecSplice.exists_kv`**: for small sections `Θ(n, h)` is `kv` of the reading, for `s ≥ s₁`.
* `coS`, `liS`: the sections with the readings after the two coretractions.
* **`tn_coS`**: the glued map of `Θ(coS ξ)` on `[s₁, R - s₁]` is `kv` of the glued map of the readings of `ξ`. The average is taken in the chart `κ_j`.
* **`tn_inv`**: the glued map of `ũ` on `[s₁, R - s₁]` is `kv` of the glued map of the readings of `η`, if `Θ(η) = ũ` for `s ≤ R/2 + 1`.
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

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  {Λ : PairLink D} {d : ℕ} {c : F ≃L[ℝ] RN d} {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}
  {β : ℝ → ℝ} (hβ : IsCutoff β)


local notation "pl[" 𝔅 ", " q ", " p "]" => NodedSurface.polar (NodedSurface.sigma _) (BuildingDisks.chart 𝔅 (pairPt q)) p

/-! ## 1. The neck of an element -/

section Neck

variable (𝔅 L β) in
/-- **The glued map of `(r, a, ũ)` on the neck of the pair `j`.** -/
def tn (x : (GSp δ hB N) 0) (j : Pr B) : ℝ × ℝ → Tgt N :=
  nk β (pairGl x j) (shE hB x.1 j) (fun p => mapOf δ 𝔅 L hB x.2.2 pl[𝔅, (j, false), p]) (fun p => mapOf δ 𝔅 L hB x.2.2 pl[𝔅, (j, true), p])

/-- The shift of the neck of a pair. -/
def flS (hB : B.IsBuilding 3 (δ.δ 0).δ) (r : Fin B.top → ℝ) : Pr B → ℝ
  | .inl z => gluedShift r (ifaceIdx hB z).castSucc
  | .inr e => gluedShift r (flo hB (nodeL e))

lemma tn_iface (x : (GSp δ hB N) 0) (z : IfacePair B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (pairGl x (.inl z))) :
    ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p = tn 𝔅 L β x (.inl z) p :=
  nk_congr (mapOf_lower 𝔅 L z x.2.2 hp).symm (mapOf_upper 𝔅 L z x.2.2 (p := (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2)) (sub_nonneg.2 hp')).symm

lemma tn_node (x : (GSp δ hB N) 0) (e : FloorNode B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (pairGl x (.inr e))) :
    nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p = tn 𝔅 L β x (.inr e) p := by
  refine Eq.trans ?_ (nk_congr (X := nodeX (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2) (Y := nodeY (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2)
    (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp).symm (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 (p := (glLength (pairGl x (.inr e)) - p.1, glTwist (pairGl x (.inr e)) - p.2)) (sub_nonneg.2 hp')).symm)
  change _ = _ + _ • tShift 0 _
  rw [tShift_zero]; rfl

include hβ in
/-- **The glued map in the discs of a glued pair.** -/
theorem glueAt_pair {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {j : Pr B} (h0 : pairGl x j ≠ 0)
    {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < glLength (pairGl x j)) :
    glueAt β 𝔅 L hk x pl[𝔅, (j, false), p] = tShift (flS hB x.1 j) (tn 𝔅 L β x j p) ∧
      glueAt β 𝔅 L hk x pl[𝔅, (j, true), p] = tShift (flS hB x.1 j) (tn 𝔅 L β x j (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2)) := by
  rcases j with z | e
  · have h1 := glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hx z ((pairGl_iface_ne hx).1 h0) hp hp'
    exact ⟨h1.1.trans (congrArg _ (tn_iface x z hp hp'.le)), h1.2.trans (congrArg _ (tn_iface x z (p := (_, _)) (sub_nonneg.2 hp'.le) (sub_le_self _ hp)))⟩
  · have h1 := glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hx e h0 hp hp'
    exact ⟨h1.1.trans (congrArg _ (tn_node x e hp hp'.le)), h1.2.trans (congrArg _ (tn_node x e (p := (_, _)) (sub_nonneg.2 hp'.le) (sub_le_self _ hp)))⟩

/-- `|a_j| < 1/4` on the domain of `τ`. -/
lemma norm_pairGl {x : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) (j : Pr B) : ‖pairGl x j‖ < 1 / 4 := by
  rw [pairGl_eq]; exact norm_glPar_lt_quarter hβ hx _

/-- **The values of `τ(r, a, ũ)` for `s ≤ R/2 + 1`** are the glued map. -/
theorem mapOf_tau_half {x : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) {j : Pr B} (h0 : pairGl x j ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (pairGl x j) / 2 + 1) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) pl[𝔅, (j, false), p] = tn 𝔅 L β x j p ∧
      tShift (shE hB x.1 j) (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) pl[𝔅, (j, true), p]) = tn 𝔅 L β x j (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2) := by
  have hR := three_lt_half h0 (norm_pairGl hβ hx j)
  rcases j with z | e
  · have hr := (hx.2 _).lt_of_ne' ((pairGl_iface_ne (mem_glueDom_of_tauDom hx)).1 h0)
    have h1 := ifX_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) hr (mem_corePar hx z) (ifaceH 𝔅 L hB z x.2.2) hp hp'
    have h2 := ifY_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) hr (mem_corePar hx z) (ifaceH 𝔅 L hB z x.2.2) hp hp'
    refine ⟨((mapOf_tau_lower hx z hp).trans h1).trans (tn_iface x z hp (by linarith)), ((congrArg (tShift _) (mapOf_tau_upper hx z hp)).trans h2).trans ?_⟩
    exact tn_iface x z (p := (_, _)) (by change 0 ≤ glLength (pairGl x (.inl z)) - p.1; linarith) (sub_le_self _ hp)
  · have h1 := nodeX_nodeCo hβ (a := x.2.1 e) h0 (hx.1.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 hp hp'
    have h2 := nodeY_nodeCo hβ (a := x.2.1 e) h0 (hx.1.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 hp hp'
    refine ⟨((mapOf_tau_nodeL hx e hp).trans h1).trans (tn_node x e hp (by linarith)), ?_⟩
    change tShift 0 _ = _
    rw [tShift_zero]
    refine ((mapOf_tau_nodeR hx e hp).trans h2).trans (tn_node x e (p := (_, _)) (by change 0 ≤ glLength (pairGl x (.inr e)) - p.1; linarith) (sub_le_self _ hp))

end Neck

/-! ## 2. The inverse of the chart -/

variable (Λ c) in
/-- The map `(t, w) ↦ (t, κ_j⁻¹(w))`. -/
def kv (j : Pr B) (w : Tgt d) : Tgt N := (w.1, L.emb ((Λ.ch j).symm (c.symm w.2)))

lemma kv_tShift (j : Pr B) (s : ℝ) (w : Tgt d) : kv Λ c j (tShift s w) = tShift s (kv Λ c j w) := rfl

lemma kv_mem (j : Pr B) (w : Tgt d) : (kv Λ c j w).2 ∈ range L.emb := mem_range_self _

/-- It is injective on the image of the chart. -/
lemma kv_inj (𝒜 : Ambient J (emC L)) {j : Pr B} {w w' : Tgt d} (h1 : c.symm w.2 ∈ (Λ.ch j).target) (h2 : c.symm w'.2 ∈ (Λ.ch j).target) (e : kv Λ c j w = kv Λ c j w') : w = w' := by
  refine Prod.ext (congrArg (fun q : Tgt N => q.1) e) (c.symm.injective ((Λ.ch j).symm.injOn h1 h2 (emC_embedding L 𝒜.emb (congrArg (fun q : Tgt N => q.2) e))))

namespace SecSplice

variable (M : SecMap D 𝒜 h) (T : SecSplice Λ c 𝒜 h)

include T in
/-- **For small sections `Θ(n, h)` is `kv` of the reading.** -/
theorem exists_kv : ∃ ρ > 0, ∀ ξ, SecSp.par ξ ∈ M.O → ∀ j b, ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → ‖(SecSp.tot D ξ pl[𝔅, (j, b), p]).2‖ < ρ →
    c.symm (hlf Λ c j b (T.rd j ξ) p).2 ∈ (Λ.ch j).target ∧ mapOf δ 𝔅 L hB (M.fwd ξ) pl[𝔅, (j, b), p] = kv Λ c j (hlf Λ c j b (T.rd j ξ) p) := by
  classical
  choose ρ hρ hl using Λ.linear
  obtain ⟨ρ₀, h0, h1⟩ : ∃ ρ₀ > 0, ∀ q, ρ₀ ≤ ρ q := by
    rcases isEmpty_or_nonempty (Pr B × Bool) with _ | _
    · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
    · obtain ⟨q, hq⟩ := Finite.exists_min ρ; exact ⟨ρ q, hρ q, hq⟩
  refine ⟨ρ₀, h0, fun ξ hξ j b p hp hs => ?_⟩
  obtain ⟨n1, n2, n3⟩ := T.near (j, b) p hp
  obtain ⟨v, hv⟩ := SecSp.tot_tan (D := D) ξ pl[𝔅, (j, b), p]
  obtain ⟨l1, l2⟩ := hl (j, b) _ n2 v (by rw [← hv]; exact hs.trans_le (h1 _))
  have hK := Λ.sub _ n2
  have e1 : c.symm (hlf Λ c j b (T.rd j ξ) p).2 = Λ.ch j (B.u pl[𝔅, (j, b), p]) + chartD E (Λ.ch j) (B.u pl[𝔅, (j, b), p]) v := by
    rw [T.hlf_rd j b ξ p hp]
    change c.symm (c _) = _
    rw [c.symm_apply_apply, Λ.ext_eq j _ hK, hv, Λ.Θ_tan j _ hK]
  refine ⟨by rw [e1]; exact l1, ?_⟩
  rw [M.mapOf_fwd ξ hξ _ n1, cvT_apply]
  refine Prod.ext ?_ ?_
  · change B.a _ + (SecSp.tot D ξ _).1 = (hlf Λ c j b (T.rd j ξ) p).1
    rw [T.hlf_rd j b ξ p hp]; rfl
  · change (crdN N).symm (S.F.e (S.χ _, emC L _, (SecSp.tot D ξ _).2)) = L.emb ((Λ.ch j).symm (c.symm (hlf Λ c j b (T.rd j ξ) p).2))
    rw [e1, n3, hv, l2]
    exact (crdN N).symm_apply_apply _

/-! ## 3. The sections after the coretractions -/

variable (ρ : Fin B.top → ℝ) (α : FloorNode B → ℂ)

/-- The section with the readings after the coretraction with the average. -/
def coS (ξ : (SecSp 𝒜 h) 0) : (SecSp 𝒜 h) 0 := T.md (fun j => coE Λ c hβ ρ α j (T.rd j ξ)) ξ

/-- The section with the readings after the coretraction of the splicing. -/
def liS (ξ : (SecSp 𝒜 h) 0) : (SecSp 𝒜 h) 0 := T.md (fun j => liE Λ c hβ ρ α j (T.rd j ξ)) ξ

variable {ρ α}

lemma glE_rd_md (x : ∀ j, El Λ c j) (ξ : (SecSp 𝒜 h) 0) (j : Pr B) : glE Λ c ρ α j (T.rd j (T.md x ξ)) = glE Λ c ρ α j (x j) :=
  glE_congr fun z e => by subst e; exact (T.rd_par z _).trans (congrFun (congrArg Prod.fst (T.par_md x ξ)) z)

lemma pairGl_eq_glE {v : (ZSp δ hB N) 0} {ξ : (SecSp 𝒜 h) 0} (e : (ZSp.par v).1 = (SecSp.par ξ).1) (j : Pr B) : pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, v) j = glE Λ c ρ α j (T.rd j ξ) := by
  rcases j with z | e'
  · exact congrArg (fun q => parGl (perOf B z.1.1) (ρ (ifaceIdx hB z), q)) ((congrFun e z).trans (T.rd_par z ξ).symm)
  · rfl

/-- The neck of `Θ(coS ξ)`. -/
lemma pairGl_coS (ξ : (SecSp 𝒜 h) 0) (j : Pr B) : pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, M.fwd (T.coS hβ ρ α ξ)) j = glE Λ c ρ α j (T.rd j ξ) := by
  rw [T.pairGl_eq_glE (ξ := T.coS hβ ρ α ξ) (congrArg Prod.fst (M.par_fwd _)), coS, glE_rd_md, glE_coE]

section Values

variable (hρ : ∀ m, 0 ≤ ρ m) {ρ₀ : ℝ}
  (hkv : ∀ ξ, SecSp.par ξ ∈ M.O → ∀ j b, ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → ‖(SecSp.tot D ξ pl[𝔅, (j, b), p]).2‖ < ρ₀ →
    c.symm (hlf Λ c j b (T.rd j ξ) p).2 ∈ (Λ.ch j).target ∧ mapOf δ 𝔅 L hB (M.fwd ξ) pl[𝔅, (j, b), p] = kv Λ c j (hlf Λ c j b (T.rd j ξ) p))
include hkv

include hρ in
/-- **The values of `Θ(coS ξ)` for `s₁ ≤ s ≤ R/2 + 1`.** -/
theorem mapOf_coS {ξ : (SecSp 𝒜 h) 0} (hO : SecSp.par (T.coS hβ ρ α ξ) ∈ M.O) (hsm : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ ρ α ξ) y).2‖ < ρ₀) {j : Pr B}
    (hd : T.rd j ξ ∈ dmE Λ c ρ α j) (h0 : glE Λ c ρ α j (T.rd j ξ) ≠ 0) {p : ℝ × ℝ} (hp : T.s₁ ≤ p.1) (hp' : p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 + 1) :
    mapOf δ 𝔅 L hB (M.fwd (T.coS hβ ρ α ξ)) pl[𝔅, (j, false), p] = kv Λ c j (nkE Λ c ρ α β j (T.rd j ξ) p) ∧
      tShift (shE hB ρ j) (mapOf δ 𝔅 L hB (M.fwd (T.coS hβ ρ α ξ)) pl[𝔅, (j, true), p]) =
        kv Λ c j (nkE Λ c ρ α β j (T.rd j ξ) (glLength (glE Λ c ρ α j (T.rd j ξ)) - p.1, glTwist (glE Λ c ρ α j (T.rd j ξ)) - p.2)) := by
  have h1 := hlf_coE hβ hρ hd h0 (T.nonneg hp) hp'
  refine ⟨?_, ?_⟩
  · rw [(hkv _ hO j false p hp (hsm _ (T.near (j, false) p hp).1)).2, coS, T.hlf_md _ _ j false hp, h1.1]
  · rw [(hkv _ hO j true p hp (hsm _ (T.near (j, true) p hp).1)).2, coS, T.hlf_md _ _ j true hp, ← kv_tShift, h1.2]

include hρ in
/-- **The glued map of `Θ(coS ξ)`** on `[s₁, R - s₁]` is `kv` of the glued map of the readings of `ξ`. -/
theorem tn_coS {ξ : (SecSp 𝒜 h) 0} (hO : SecSp.par (T.coS hβ ρ α ξ) ∈ M.O) (hsm : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ ρ α ξ) y).2‖ < ρ₀) {j : Pr B}
    (hd : T.rd j ξ ∈ dmE Λ c ρ α j) (h0 : glE Λ c ρ α j (T.rd j ξ) ≠ 0) {p : ℝ × ℝ} (hp : T.s₁ ≤ p.1)
    (hp' : p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) - T.s₁) :
    tn 𝔅 L β (ρ, α, M.fwd (T.coS hβ ρ α ξ)) j p = kv Λ c j (nkE Λ c ρ α β j (T.rd j ξ) p) := by
  have key := fun q hq hq' => T.mapOf_coS hβ M hρ hkv hO hsm hd h0 (p := q) hq hq'
  rw [tn, pairGl_coS]
  refine nk_eq hβ _ _ _ _ (p := p) (fun h1 => (key p hp h1).1) fun h1 => ?_
  have h2 := (key (glLength (glE Λ c ρ α j (T.rd j ξ)) - p.1, glTwist (glE Λ c ρ α j (T.rd j ξ)) - p.2) (by simp only; linarith) (by simp only; linarith)).2
  simp only [sub_sub_cancel] at h2
  exact h2

include hβ in
/-- **The glued map of `ũ`** on `[s₁, R - s₁]` is `kv` of the glued map of the readings of `η`, if `Θ(η) = ũ` for `s ≤ R/2 + 1` and the two halves of `ũ` are the glued map there. -/
theorem tn_inv {η : (SecSp 𝒜 h) 0} {v : (ZSp δ hB N) 0} (hO : SecSp.par η ∈ M.O) (hsm : ∀ y ∉ B.punct, ‖(SecSp.tot D η y).2‖ < ρ₀) {j : Pr B}
    (hh : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) / 2 + 1 → mapOf δ 𝔅 L hB v pl[𝔅, (j, false), p] = tn 𝔅 L β (ρ, α, v) j p ∧
      tShift (shE hB ρ j) (mapOf δ 𝔅 L hB v pl[𝔅, (j, true), p]) = tn 𝔅 L β (ρ, α, v) j (glLength (glE Λ c ρ α j (T.rd j η)) - p.1, glTwist (glE Λ c ρ α j (T.rd j η)) - p.2))
    (hf : ∀ b, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) / 2 + 1 → mapOf δ 𝔅 L hB (M.fwd η) pl[𝔅, (j, b), p] = mapOf δ 𝔅 L hB v pl[𝔅, (j, b), p])
    {p : ℝ × ℝ} (hp : T.s₁ ≤ p.1) (hp' : p.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) - T.s₁) :
    tn 𝔅 L β (ρ, α, v) j p = kv Λ c j (nkE Λ c ρ α β j (T.rd j η) p) := by
  set R := glLength (glE Λ c ρ α j (T.rd j η)) with hR
  set ϑ := glTwist (glE Λ c ρ α j (T.rd j η)) with hϑ
  have kf := fun b q hq => hkv η hO j b q hq (hsm _ (T.near (j, b) q hq).1)
  have k1 : p.1 ≤ R / 2 + 1 → c.symm (hlf Λ c j false (T.rd j η) p).2 ∈ (Λ.ch j).target ∧ kv Λ c j (hlf Λ c j false (T.rd j η) p) = tn 𝔅 L β (ρ, α, v) j p := fun h1 =>
    ⟨(kf false p hp).1, by rw [← (kf false p hp).2, hf false p (T.nonneg hp) h1, (hh p (T.nonneg hp) h1).1]⟩
  have k2 : R / 2 - 1 ≤ p.1 → c.symm (tShift (shE hB ρ j) (hlf Λ c j true (T.rd j η) (R - p.1, ϑ - p.2))).2 ∈ (Λ.ch j).target ∧
      kv Λ c j (tShift (shE hB ρ j) (hlf Λ c j true (T.rd j η) (R - p.1, ϑ - p.2))) = tn 𝔅 L β (ρ, α, v) j p := fun h1 => by
    have hq : T.s₁ ≤ (R - p.1, ϑ - p.2).1 := by simp only; linarith
    have hq' : (R - p.1, ϑ - p.2).1 ≤ R / 2 + 1 := by simp only; linarith
    refine ⟨(kf true _ hq).1, ?_⟩
    have h2 := (hh _ (T.nonneg hq) hq').2
    simp only [sub_sub_cancel] at h2
    rw [kv_tShift, ← (kf true _ hq).2, hf true _ (T.nonneg hq) hq', h2]
  rcases le_total p.1 (R / 2 + 1) with h1 | h1
  · rw [← (k1 h1).2]
    refine congrArg _ (nk_eq hβ _ _ _ _ (fun _ => rfl) fun h2 => ?_).symm
    exact kv_inj 𝒜 (k2 h2).1 (k1 h1).1 ((k2 h2).2.trans (k1 h1).2.symm)
  · rw [← (k2 (by linarith)).2]
    refine congrArg _ (nk_eq hβ _ _ _ _ (fun h2 => ?_) fun _ => rfl).symm
    exact kv_inj 𝒜 (k1 h2).1 (k2 (by linarith)).1 ((k1 h2).2.trans (k2 (by linarith)).2.symm)

end Values

end SecSplice

end SFT.Filler
