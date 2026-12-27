import SFT.Building.StraightenSplitFree

/-!
# Decomposition of glued surfaces: the representatives depend continuously on the parameters

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

If the trivial cylinders of a list are removed, a point `p` near an end is represented by a point `repAll p`, which may lie on one of the cylinders. Here the coordinates at the ends, the constants and the parametrizations of the cylinders depend on a parameter `w`. The map `(w, p) ↦ repAll p` is not
continuous where the representative changes from one component to the next one, but its image in the glued surface is.

* `ParEnds`: the discs and the constants depend continuously on `w` near `w₀`.
* `OffCentre`: a point which is not the centre of a disc.
* **`CylHyp.exists_cont_rep`**: near `(w₀, p₀)`, `p₀` not a centre, there is a map `n`, continuous at `(w₀, p₀)`, with `Θ_w(n(w, p)) = Θ_w(repAll p)`. This holds also if some of the constants at `w₀` are `0`.
* **`EndPairs.isEndGluing_cls`**: every pairing with small constants has a gluing, onto a set of classes.
* **`CylHypFree.exists_cont_rep`**: the same for lists of cylinders with free ends, near an end which is not paired.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology

noncomputable section

namespace SFT

variable {S T E ι W : Type}

/-! ## 1. The dependence on the parameter -/

/-- **The discs and the constants depend continuously on `w`** near `w₀`, at the points of `G`. -/
structure ParEnds [TopologicalSpace W] [TopologicalSpace S] (G : Set S) (A : Set E) (𝔇 : W → EndDiscs S E) (c : W → E → ℂ) (w₀ : W) : Prop where
  mem : ∀ e ∈ A, ∀ p₀ ∈ G, p₀ ∈ (𝔇 w₀).D e → ∀ᶠ x : W × S in 𝓝 (w₀, p₀), x.2 ∈ (𝔇 x.1).D e
  cont : ∀ e ∈ A, ∀ p₀ ∈ G, p₀ ∈ (𝔇 w₀).D e → ContinuousAt (fun x : W × S => (𝔇 x.1).h e x.2) (w₀, p₀)
  far : ∀ e ∈ A, ∀ p₀ ∈ G, p₀ ∉ (𝔇 w₀).D e → ∀ ρ < 1, ∀ᶠ x : W × S in 𝓝 (w₀, p₀), x.2 ∈ (𝔇 x.1).D e → ρ < ‖(𝔇 x.1).h e x.2‖
  const : ∀ e ∈ A, ContinuousAt (fun w => c w e) w₀

/-- The point `p` is not the centre of a disc. -/
def EndDiscs.OffCentre (𝔇 : EndDiscs S E) (A : Set E) (p : S) : Prop := ∀ e ∈ A, p ∈ 𝔇.D e → 𝔇.h e p ≠ 0

section Step

variable [TopologicalSpace W] [TopologicalSpace S] {G : Set S} {A : Set E} {𝔇 : W → EndDiscs S E} {c : W → E → ℂ} {w₀ : W} {r : ℝ} {p₀ : S} {σ : E → E} {U : Set S}

/-- A point outside the disc `|h| ≤ |c| / r` stays outside. -/
theorem ParEnds.eventually_lt (P : ParEnds G A 𝔇 c w₀) (hr : 0 < r) (hr1 : r ≤ 1) {e : E} (he : e ∈ A) (hp : p₀ ∈ G) (hc : ‖c w₀ e‖ < r ^ 2) (h : p₀ ∈ (𝔇 w₀).D e → ‖c w₀ e‖ < r * ‖(𝔇 w₀).h e p₀‖) :
    ∀ᶠ x : W × S in 𝓝 (w₀, p₀), x.2 ∈ (𝔇 x.1).D e → ‖c x.1 e‖ < r * ‖(𝔇 x.1).h e x.2‖ := by
  have hc' : Tendsto (fun x : W × S => ‖c x.1 e‖) (𝓝 (w₀, p₀)) (𝓝 ‖c w₀ e‖) := ((P.const e he).tendsto.comp (continuous_fst.tendsto (w₀, p₀))).norm
  by_cases hd : p₀ ∈ (𝔇 w₀).D e
  · exact (hc'.eventually_lt ((P.cont e he p₀ hp hd).tendsto.norm.const_mul r) (h hd)).mono fun x hx _ => hx
  · obtain ⟨ρ, h1, h2⟩ := exists_between (show ‖c w₀ e‖ / r < r by rw [div_lt_iff₀ hr, ← pow_two]; exact hc)
    rw [div_lt_iff₀' hr] at h1
    filter_upwards [hc'.eventually_lt_const h1, P.far e he p₀ hp hd ρ (h2.trans_le hr1)] with x a1 a2 hx
    exact a1.trans (mul_lt_mul_of_pos_left (a2 hx) hr)

/-- **The domain is open**, also in the parameter, except at the centres. -/
theorem ParEnds.eventually_dom [Finite E] (P : ParEnds G A 𝔇 c w₀) (hr : 0 < r) (hr1 : r ≤ 1) (hU : IsOpen U) (hp : p₀ ∈ G) (hc : ∀ e ∈ A, ‖c w₀ e‖ < r ^ 2) (h : p₀ ∈ (⟨A, σ, c w₀⟩ : EndPairs E).dom (𝔇 w₀) r U) (h0 : (𝔇 w₀).OffCentre A p₀) :
    ∀ᶠ x : W × S in 𝓝 (w₀, p₀), x.2 ∈ (⟨A, σ, c x.1⟩ : EndPairs E).dom (𝔇 x.1) r U := by
  have h1 : ∀ e : E, ∀ᶠ x : W × S in 𝓝 (w₀, p₀), e ∈ A → x.2 ∈ (𝔇 x.1).D e → ‖c x.1 e‖ < r * ‖(𝔇 x.1).h e x.2‖ := fun e => by
    by_cases he : e ∈ A
    · refine (P.eventually_lt hr hr1 he hp (hc e he) fun hd => ?_).mono fun x hx _ => hx
      by_cases hz : c w₀ e = 0
      · rw [hz, norm_zero]; exact mul_pos hr (norm_pos_iff.2 (h0 e he hd))
      · exact h.2 e he hz hd
    · exact Eventually.of_forall fun x hx => absurd hx he
  filter_upwards [eventually_all.2 h1, (continuous_snd.tendsto (w₀, p₀)).eventually (hU.mem_nhds h.1)] with x a1 a2
  exact ⟨a2, fun e he _ hd => a1 e he hd⟩

variable {Θ : W → S → T} {R : W → Set T} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : W → ℂ → S} {s : ℂ}

/-- The constants after the removal of a cylinder are continuous. -/
theorem ParEnds.drop (P : ParEnds G A 𝔇 c w₀) (h₁ : e₁ ∈ A) (h₂ : e₂ ∈ A) : ParEnds G (A \ {e₁, e₂}) 𝔇 (fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop e₁ e₂ s).c) w₀ := by
  classical
  refine ⟨fun e he => P.mem e he.1, fun e he => P.cont e he.1, fun e he => P.far e he.1, fun e he => ?_⟩
  by_cases h : e = σ e₁ ∨ e = σ e₂
  · have : (fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop e₁ e₂ s).c e) = fun w => c w e₁ * c w e₂ / s ^ 2 := funext fun w => if_pos h
    rw [this]; exact ((P.const e₁ h₁).mul (P.const e₂ h₂)).div_const _
  · have : (fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop e₁ e₂ s).c e) = fun w => c w e := funext fun w => if_neg h
    rw [this]; exact P.const e he.1

/-- The representative on the cylinder. -/
theorem DropHyp.exists_cont_deep [Finite E] (P : ParEnds G A 𝔇 c w₀) (hU : IsOpen U) (hC : IsClosed C) (hg₂ : ∀ t, ContinuousAt (fun q : W × ℂ => g₂ q.1 q.2) (w₀, t)) (hG₂ : ∀ t, g₂ w₀ t ∈ G)
    (H : ∀ᶠ w in 𝓝 w₀, DropHyp r U (𝔇 w) ⟨A, σ, c w⟩ (Θ w) (R w) C e₁ e₂ (g₁ w) (g₂ w) s) (hp : p₀ ∈ G) (hd : p₀ ∈ ((⟨A, σ, c w₀⟩ : EndPairs E).drop e₁ e₂ s).dom (𝔇 w₀) r (U \ C)) (h0 : (𝔇 w₀).OffCentre (A \ {e₁, e₂}) p₀)
    (h : (⟨A, σ, c w₀⟩ : EndPairs E).IsDeep (𝔇 w₀) r e₁ p₀) :
    ∃ n : W × S → S, ContinuousAt n (w₀, p₀) ∧ n (w₀, p₀) ∈ G ∧ (𝔇 w₀).OffCentre A (n (w₀, p₀)) ∧ n (w₀, p₀) ∈ C ∧
      ∀ᶠ x : W × S in 𝓝 (w₀, p₀), n x ∈ (⟨A, σ, c x.1⟩ : EndPairs E).dom (𝔇 x.1) r U ∧ Θ x.1 (n x) = Θ x.1 (dropRep ⟨A, σ, c x.1⟩ (𝔇 x.1) r e₁ e₂ (g₁ x.1) (g₂ x.1) s x.2) := by
  have H₀ := H.self_of_nhds
  have hmA : σ e₁ ∈ A := H₀.a_mem.1
  have hlt := H₀.deep_lt h
  have hc0 : c w₀ e₁ ≠ 0 := h.2.1
  have hh0 : (𝔇 w₀).h (σ e₁) p₀ ≠ 0 := h0 _ H₀.a_mem h.1
  have hs := H₀.s_ne
  have hct := P.cont _ hmA p₀ hp h.1
  have hcc : ContinuousAt (fun x : W × S => c x.1 e₁) (w₀, p₀) := ContinuousAt.comp (g := fun w => c w e₁) (f := Prod.fst) (P.const e₁ H₀.mem₁) continuousAt_fst
  have ht : ContinuousAt (fun x : W × S => s * (𝔇 x.1).h (σ e₁) x.2 / c x.1 e₁) (w₀, p₀) := (continuousAt_const.mul hct).div hcc hc0
  have ht0 : s * (𝔇 w₀).h (σ e₁) p₀ / c w₀ e₁ ≠ 0 := div_ne_zero (mul_ne_zero hs hh0) hc0
  refine ⟨fun x => g₂ x.1 (s * (𝔇 x.1).h (σ e₁) x.2 / c x.1 e₁), ?_, hG₂ _, fun e he hpe => ?_, H₀.cyl.mem₂ _, ?_⟩
  · exact ContinuousAt.comp (g := fun q : W × ℂ => g₂ q.1 q.2) (f := fun x : W × S => (x.1, s * (𝔇 x.1).h (σ e₁) x.2 / c x.1 e₁)) (hg₂ _) (continuousAt_fst.prodMk ht)
  · rcases H₀.mem_C (H₀.cyl.mem₂ _) he hpe with rfl | rfl
    · have h2 := H₀.val_g₂ hpe
      change (𝔇 w₀).h e (g₂ w₀ _) ≠ 0
      rw [h2.2]; exact div_ne_zero hs h2.1
    · change (𝔇 w₀).h e (g₂ w₀ _) ≠ 0
      rw [H₀.cyl.val₂ _ ((H₀.cyl.disc₂ _).1 hpe)]; exact mul_ne_zero hs ht0
  · have h5 := (P.drop (σ := σ) (s := s) H₀.mem₁ H₀.mem₂).eventually_dom (σ := ((⟨A, σ, c w₀⟩ : EndPairs E).drop e₁ e₂ s).σ) H₀.r_pos H₀.r_le (hU.sdiff hC) hp (fun e he => H₀.isPairing.c_lt e he) hd h0
    filter_upwards [(continuous_fst.tendsto (w₀, p₀)).eventually H, h5, P.mem _ hmA p₀ hp h.1, hcc.eventually_ne hc0, hct.norm.eventually_lt_const hlt] with x a1 a2 a3 a4 a5
    exact ⟨a1.through_mem a2 a3 a4 a5, (a1.drop_through a2 a3 a4 a5).symm⟩

/-- **One cylinder**: near `(w₀, p₀)` the class of the representative is given by a map which is continuous at `(w₀, p₀)`. -/
theorem DropHyp.exists_cont [Finite E] (P : ParEnds G A 𝔇 c w₀) (hU : IsOpen U) (hC : IsClosed C) (hg₁ : ∀ t, ContinuousAt (fun q : W × ℂ => g₁ q.1 q.2) (w₀, t)) (hg₂ : ∀ t, ContinuousAt (fun q : W × ℂ => g₂ q.1 q.2) (w₀, t))
    (hG₁ : ∀ t, g₁ w₀ t ∈ G) (hG₂ : ∀ t, g₂ w₀ t ∈ G)
    (H : ∀ᶠ w in 𝓝 w₀, DropHyp r U (𝔇 w) ⟨A, σ, c w⟩ (Θ w) (R w) C e₁ e₂ (g₁ w) (g₂ w) s) (hp : p₀ ∈ G) (hd : p₀ ∈ ((⟨A, σ, c w₀⟩ : EndPairs E).drop e₁ e₂ s).dom (𝔇 w₀) r (U \ C)) (h0 : (𝔇 w₀).OffCentre (A \ {e₁, e₂}) p₀) :
    ∃ n : W × S → S, ContinuousAt n (w₀, p₀) ∧ n (w₀, p₀) ∈ G ∧ (𝔇 w₀).OffCentre A (n (w₀, p₀)) ∧ (n (w₀, p₀) = p₀ ∨ n (w₀, p₀) ∈ C) ∧
      ∀ᶠ x : W × S in 𝓝 (w₀, p₀), n x ∈ (⟨A, σ, c x.1⟩ : EndPairs E).dom (𝔇 x.1) r U ∧ Θ x.1 (n x) = Θ x.1 (dropRep ⟨A, σ, c x.1⟩ (𝔇 x.1) r e₁ e₂ (g₁ x.1) (g₂ x.1) s x.2) := by
  have H₀ := H.self_of_nhds
  by_cases h1 : (⟨A, σ, c w₀⟩ : EndPairs E).IsDeep (𝔇 w₀) r e₁ p₀
  · obtain ⟨n, a1, a2, a3, a4, a5⟩ := DropHyp.exists_cont_deep P hU hC hg₂ hG₂ H hp hd h0 h1
    exact ⟨n, a1, a2, a3, Or.inr a4, a5⟩
  by_cases h2 : (⟨A, σ, c w₀⟩ : EndPairs E).IsDeep (𝔇 w₀) r e₂ p₀
  · obtain ⟨n, a1, a2, a3, a4, a5⟩ := DropHyp.exists_cont_deep P hU hC hg₁ hG₁ (H.mono fun w h => h.symm) hp (by rwa [H₀.drop_symm]) (by rwa [pair_comm]) h2
    refine ⟨n, a1, a2, a3, Or.inr a4, ?_⟩
    filter_upwards [a5, (continuous_fst.tendsto (w₀, p₀)).eventually H] with x b1 b2
    exact ⟨b1.1, b1.2.trans (congrArg (Θ x.1) (b2.rep_symm x.2))⟩
  -- the point is not moved
  have hoff : (𝔇 w₀).OffCentre A p₀ := fun e he hpe => by
    refine h0 e ⟨he, ?_⟩ hpe
    rintro (h | h)
    · exact hd.1.2 (H₀.cyl.sub₁ (h ▸ hpe))
    · exact hd.1.2 (H₀.cyl.sub₂ ((show e = e₂ from h) ▸ hpe))
  have key : ∀ e ∈ A, ¬ (⟨A, σ, c w₀⟩ : EndPairs E).IsDeep (𝔇 w₀) r e p₀ → ∀ᶠ x : W × S in 𝓝 (w₀, p₀), ¬ (⟨A, σ, c x.1⟩ : EndPairs E).IsDeep (𝔇 x.1) r e x.2 := fun e he h => by
    have hm := H₀.glue.pairs.mem e he
    have hcσ := H₀.glue.pairs.c_σ e he
    have h3 := P.eventually_lt H₀.r_pos H₀.r_le (e := σ e) hm hp (H₀.glue.pairs.c_lt _ hm) fun hd' => by
      have h4 := norm_pos_iff.2 (hoff _ hm hd')
      by_cases hz : c w₀ (σ e) = 0
      · rw [hz, norm_zero]; exact mul_pos H₀.r_pos h4
      · exact not_le.1 fun hle => h ⟨hd', fun h => hz (hcσ.trans h), hle.trans_eq (congrArg norm hcσ)⟩
    filter_upwards [h3, (continuous_fst.tendsto (w₀, p₀)).eventually H] with x b1 b2 b3
    exact absurd b3.2.2 (not_le.2 ((congrArg norm (b2.glue.pairs.c_σ e he).symm).trans_lt (b1 b3.1)))
  refine ⟨Prod.snd, continuousAt_snd, hp, hoff, Or.inl rfl, ?_⟩
  have hd₀ := H₀.mem_of_not hd h1 h2
  filter_upwards [P.eventually_dom (σ := σ) H₀.r_pos H₀.r_le hU hp (fun e he => H₀.glue.pairs.c_lt e he) hd₀ hoff, key _ H₀.mem₁ h1, key _ H₀.mem₂ h2] with x a1 a2 a3
  exact ⟨a1, (congrArg (Θ x.1) (DropHyp.rep_not a2 a3)).symm⟩

end Step

/-! ## 2. All cylinders of the list -/

/-- **The class of `repAll p` is given by a map which is continuous at `(w₀, p₀)`**, if `p₀` is not the centre of a disc. -/
theorem CylHyp.exists_cont_rep [TopologicalSpace W] [TopologicalSpace S] [Finite E] {G : Set S} {𝔇 : W → EndDiscs S E} {w₀ : W} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {C : ι → Set S} {e₁ e₂ : ι → E} {g₁ g₂ : W → ι → ℂ → S} {s : ι → ℂ} {up : E → Prop} {ℓ : E → ℤ} (K : List ι) :
    ∀ {U : Set S} {A : Set E} {σ : E → E} {c : W → E → ℂ} {Θ : W → S → T} {R : W → Set T},
    (∀ᶠ w in 𝓝 w₀, IsEndGluing r U (𝔇 w) ⟨A, σ, c w⟩ (Θ w) (R w) ∧ CylHyp U (𝔇 w) ⟨A, σ, c w⟩ ⟨C, e₁, e₂, g₁ w, g₂ w, s⟩ up ℓ K) → IsOpen U → (∀ i ∈ K, IsClosed (C i)) → ParEnds G A 𝔇 c w₀ →
    (∀ i ∈ K, ∀ t, ContinuousAt (fun q : W × ℂ => g₁ q.1 i q.2) (w₀, t) ∧ g₁ w₀ i t ∈ G) → (∀ i ∈ K, ∀ t, ContinuousAt (fun q : W × ℂ => g₂ q.1 i q.2) (w₀, t) ∧ g₂ w₀ i t ∈ G) →
    ∀ p₀ ∈ G, p₀ ∈ ((⟨A, σ, c w₀⟩ : EndPairs E).dropAll ⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ K).dom (𝔇 w₀) r (U \ ⋃ i ∈ K, C i) → (𝔇 w₀).OffCentre ((⟨A, σ, c w₀⟩ : EndPairs E).dropAll ⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ K).A p₀ →
    ∃ n : W × S → S, ContinuousAt n (w₀, p₀) ∧ n (w₀, p₀) ∈ G ∧ (𝔇 w₀).OffCentre A (n (w₀, p₀)) ∧ (n (w₀, p₀) = p₀ ∨ n (w₀, p₀) ∈ ⋃ i ∈ K, C i) ∧
      ∀ᶠ x : W × S in 𝓝 (w₀, p₀), n x ∈ (⟨A, σ, c x.1⟩ : EndPairs E).dom (𝔇 x.1) r U ∧ Θ x.1 (n x) = Θ x.1 (repAll ⟨A, σ, c x.1⟩ (𝔇 x.1) r ⟨C, e₁, e₂, g₁ x.1, g₂ x.1, s⟩ K x.2) := by
  induction K with
  | nil =>
    intro U A σ c Θ R H hU _ P _ _ p₀ hp hd h0
    have e : U \ ⋃ i ∈ ([] : List ι), C i = U := by simp
    rw [e] at hd
    have H₀ := H.self_of_nhds.1
    exact ⟨Prod.snd, continuousAt_snd, hp, h0, Or.inl rfl, (P.eventually_dom (σ := σ) hr hr1 hU hp (fun e he => H₀.pairs.c_lt e he) hd h0).mono fun x hx => ⟨hx, rfl⟩⟩
  | cons i K ih =>
    intro U A σ c Θ R H hU hC P hg₁ hg₂ p₀ hp hd h0
    have hi : i ∈ i :: K := List.mem_cons_self
    have hKi : ∀ j ∈ K, j ∈ i :: K := fun j hj => List.mem_cons_of_mem _ hj
    have D : ∀ᶠ w in 𝓝 w₀, DropHyp r U (𝔇 w) ⟨A, σ, c w⟩ (Θ w) (R w) (C i) (e₁ i) (e₂ i) (g₁ w i) (g₂ w i) (s i) := H.mono fun w h => h.2.dropHyp h.1 hr hr1
    have D₀ := D.self_of_nhds
    have eU : U \ ⋃ j ∈ i :: K, C j = (U \ C i) \ ⋃ j ∈ K, C j := by
      ext p; simp only [List.mem_cons, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union, not_or, and_assoc]
    rw [eU] at hd
    obtain ⟨n₁, a1, a2, a3, a4, a5⟩ := ih (U := U \ C i) (A := A \ {e₁ i, e₂ i}) (σ := ((⟨A, σ, c w₀⟩ : EndPairs E).drop (e₁ i) (e₂ i) (s i)).σ) (c := fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop (e₁ i) (e₂ i) (s i)).c)
      (Θ := fun w p => Θ w (dropRep ⟨A, σ, c w⟩ (𝔇 w) r (e₁ i) (e₂ i) (g₁ w i) (g₂ w i) (s i) p)) (R := fun w => _)
      (by filter_upwards [H, D] with w h1 h2 using ⟨h2.isEndGluing, h1.2.tail h1.1 hr hr1⟩) (hU.sdiff (hC i hi)) (fun j hj => hC j (hKi j hj)) (P.drop (σ := σ) D₀.mem₁ D₀.mem₂)
      (fun j hj => hg₁ j (hKi j hj)) (fun j hj => hg₂ j (hKi j hj)) p₀ hp hd h0
    have hd' := a5.self_of_nhds.1
    obtain ⟨n₂, b1, b2, b3, b4, b5⟩ := DropHyp.exists_cont P hU (hC i hi) (fun t => (hg₁ i hi t).1) (fun t => (hg₂ i hi t).1) (fun t => (hg₁ i hi t).2) (fun t => (hg₂ i hi t).2) D a2 hd' a3
    have hm : ContinuousAt (fun x : W × S => (x.1, n₁ x)) (w₀, p₀) := continuousAt_fst.prodMk a1
    refine ⟨fun x => n₂ (x.1, n₁ x), ContinuousAt.comp (g := n₂) (f := fun x : W × S => (x.1, n₁ x)) b1 hm, b2, b3, ?_, ?_⟩
    · have hun : ∀ p, p ∈ C i ∨ p ∈ ⋃ j ∈ K, C j → p ∈ ⋃ j ∈ i :: K, C j := fun p hp => by
        simpa only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union] using hp
      rcases b4 with h | h
      · change n₂ (w₀, n₁ (w₀, p₀)) = _ ∨ n₂ (w₀, n₁ (w₀, p₀)) ∈ _
        rw [h]; exact a4.imp id fun h => hun _ (Or.inr h)
      · exact Or.inr (hun _ (Or.inl h))
    · filter_upwards [a5, hm.tendsto.eventually b5] with x h1 h2
      exact ⟨h2.1, h2.2.trans h1.2⟩

/-! ## 3. A gluing for every pairing -/

/-- **The class of `p`**: the point `p` and the points which are identified with `p`. -/
def EndPairs.cls (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (p : S) : Set S := {q | p = q ∨ ∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e p q}

/-- **Every pairing with small constants has a gluing**, onto the set of the classes. -/
theorem EndPairs.isEndGluing_cls {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} (hD : 𝔇.IsDiscs U 𝔓.A) (hP : 𝔓.IsPairing r) : IsEndGluing r U 𝔇 𝔓 (𝔓.cls 𝔇 r) (𝔓.cls 𝔇 r '' 𝔓.dom 𝔇 r U) := by
  have tr : ∀ {p q q' : S}, (∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e p q) → (∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e q q') → p = q' := by
    rintro p q q' ⟨e, he, h1, h2, h3, h4⟩ ⟨e', he', k1, k2, k3, k4⟩
    obtain rfl : 𝔓.σ e = e' := hD.disj _ (hP.mem e he) _ he' q h3.1 k2.1
    rw [hP.invol e he] at k3 k4
    have hq : 𝔇.h (𝔓.σ e) q ≠ 0 := fun h => h1 (by rw [← h4, h, mul_zero])
    refine hD.inj e he h2.1 k3.1 (mul_right_cancel₀ hq ?_)
    rw [h4, mul_comm, k4, hP.c_σ e he]
  have sy : ∀ {p q : S}, (∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e p q) → ∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e q p := fun ⟨e, he, h⟩ => ⟨_, hP.mem e he, h.symm hP he⟩
  refine ⟨hD, hP, fun t => Iff.rfl, fun p _ q _ => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : q ∈ 𝔓.cls 𝔇 r q := Or.inl rfl
    rw [← h] at h1; exact h1
  · rintro (rfl | h)
    · rfl
    · ext x
      constructor
      · rintro (rfl | h')
        · exact Or.inr (sy h)
        · exact Or.inl (tr (sy h) h')
      · rintro (rfl | h')
        · exact Or.inr h
        · exact Or.inl (tr h h')

/-! ## 4. The ends which are not paired -/

/-- The pairs which remain have a gluing. -/
theorem CylHyp.isPairing_dropAll {𝒵 : CylFamily S E ι} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (K : List ι) : ∀ {𝔓 : EndPairs E} {U : Set S} {𝔇 : EndDiscs S E} {up : E → Prop} {ℓ : E → ℤ} {Θ : S → T} {R : Set T}, IsEndGluing r U 𝔇 𝔓 Θ R → CylHyp U 𝔇 𝔓 𝒵 up ℓ K → (𝔓.dropAll 𝒵 K).IsPairing r := by
  induction K with
  | nil => exact fun H _ => H.pairs
  | cons i K ih => exact fun H hK => ih (hK.dropHyp H hr hr1).isEndGluing (hK.tail H hr hr1)

section Free

variable [TopologicalSpace W] [TopologicalSpace S] {A F : Set E} {𝔇 : W → EndDiscs S E} {σ : E → E} {c : W → E → ℂ} {w₀ : W}

/-- The discs and constants with the added ends depend continuously on the parameter. -/
theorem ParEnds.plus [TopologicalSpace E] (P : ParEnds univ (A ∪ F) 𝔇 c w₀) : ParEnds (range Sum.inl) ((⟨A, σ, c w₀⟩ : EndPairs E).plus F).A (fun w => (𝔇 w).plus) (fun w => ((⟨A, σ, c w⟩ : EndPairs E).plus F).c) w₀ := by
  classical
  have hι : IsOpenEmbedding (Prod.map id Sum.inl : W × S → W × PlusDisc S E) := IsOpenEmbedding.id.prodMap .inl
  have hev : ∀ (p : S) (Pr : W × PlusDisc S E → Prop), (∀ᶠ x : W × S in 𝓝 (w₀, p), Pr (x.1, Sum.inl x.2)) → ∀ᶠ x in 𝓝 (w₀, (Sum.inl p : PlusDisc S E)), Pr x := fun p Pr h => by
    have h1 := hι.map_nhds_eq (w₀, p)
    change ∀ᶠ x in 𝓝 (Prod.map id Sum.inl (w₀, p)), Pr x
    rw [← h1, eventually_map]; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (e | f) he _ ⟨p, rfl⟩ hp
    · exact hev p _ ((P.mem e (EndPairs.mem_plus_inl.1 he) p trivial (inl_mem_plusD.1 hp)).mono fun x hx => inl_mem_plusD.2 hx)
    · exact absurd hp inl_notMem_plusD
  · rintro (e | f) he _ ⟨p, rfl⟩ hp
    · exact (hι.continuousAt_iff (x := (w₀, p))).1 (P.cont e (EndPairs.mem_plus_inl.1 he) p trivial (inl_mem_plusD.1 hp))
    · exact absurd hp inl_notMem_plusD
  · rintro (e | f) he _ ⟨p, rfl⟩ hp ρ hρ
    · exact hev p _ ((P.far e (EndPairs.mem_plus_inl.1 he) p trivial (fun h => hp (inl_mem_plusD.2 h)) ρ hρ).mono fun x hx h => hx (inl_mem_plusD.1 h))
    · exact hev p _ (Eventually.of_forall fun x h => absurd h inl_notMem_plusD)
  · rintro (e | f) he
    · by_cases h : e ∈ F
      · have : (fun w => ((⟨A, σ, c w⟩ : EndPairs E).plus F).c (Sum.inl e)) = fun _ => 0 := funext fun w => if_pos h
        rw [this]; exact continuousAt_const
      · have : (fun w => ((⟨A, σ, c w⟩ : EndPairs E).plus F).c (Sum.inl e)) = fun w => c w e := funext fun w => if_neg h
        rw [this]; exact P.const e (EndPairs.mem_plus_inl.1 he)
    · exact continuousAt_const

/-- **The representatives near an end `e` which is not paired**: near `(w₀, p₀)`, `p₀ ≠ e` in the disc at `e`, there is a map `m`, continuous at `(w₀, p₀)`, such that `m(w, p)` is the representative `repAll p`, or is identified with it. -/
theorem CylHypFree.exists_cont_rep [Finite E] {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {C : ι → Set S} {e₁ e₂ : ι → E} {g₁ g₂ : W → ι → ℂ → S} {s : ι → ℂ} {up : E → Prop} {ℓ : E → ℤ} {K : List ι} (hF : Disjoint A F)
    (H : ∀ᶠ w in 𝓝 w₀, (𝔇 w).IsDiscs univ (A ∪ F) ∧ (⟨A, σ, c w⟩ : EndPairs E).IsPairing r ∧ CylHypFree univ (𝔇 w) ⟨A, σ, c w⟩ F ⟨C, e₁, e₂, g₁ w, g₂ w, s⟩ up ℓ K) (hC : ∀ i ∈ K, IsClosed (C i)) (P : ParEnds univ (A ∪ F) 𝔇 c w₀)
    (hg₁ : ∀ i ∈ K, ∀ t, ContinuousAt (fun q : W × ℂ => g₁ q.1 i q.2) (w₀, t)) (hg₂ : ∀ i ∈ K, ∀ t, ContinuousAt (fun q : W × ℂ => g₂ q.1 i q.2) (w₀, t))
    {e : E} (he : e ∈ A ∪ F) (hne : ∀ i ∈ K, e ≠ e₁ i ∧ e ≠ e₂ i) (hnp : e ∉ (⟨A, σ, c w₀⟩ : EndPairs E).paired (⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ : CylFamily S E ι) F K) {p₀ : S} (hp : p₀ ∈ (𝔇 w₀).D e) (h0 : (𝔇 w₀).h e p₀ ≠ 0) :
    ∃ m : W × S → S, ContinuousAt m (w₀, p₀) ∧ (𝔇 w₀).OffCentre (A ∪ F) (m (w₀, p₀)) ∧ (m (w₀, p₀) = p₀ ∨ m (w₀, p₀) ∈ ⋃ i ∈ K, C i) ∧
      ∀ᶠ x : W × S in 𝓝 (w₀, p₀), m x ∈ (⟨A, σ, c x.1⟩ : EndPairs E).dom (𝔇 x.1) r univ ∧
        ∀ p', repAll ((⟨A, σ, c x.1⟩ : EndPairs E).plus F) (𝔇 x.1).plus r (⟨C, e₁, e₂, g₁ x.1, g₂ x.1, s⟩ : CylFamily S E ι).plus K (Sum.inl x.2) = Sum.inl p' → m x = p' ∨ ∃ e ∈ A, (⟨A, σ, c x.1⟩ : EndPairs E).Rel (𝔇 x.1) r e (m x) p' := by
  classical
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have hG : ∀ w, (𝔇 w).IsDiscs univ (A ∪ F) → (⟨A, σ, c w⟩ : EndPairs E).IsPairing r → IsEndGluing r (plusSet univ F) (𝔇 w).plus ((⟨A, σ, c w⟩ : EndPairs E).plus F) (((⟨A, σ, c w⟩ : EndPairs E).plus F).cls (𝔇 w).plus r) _ := fun w h1 h2 =>
    EndPairs.isEndGluing_cls (isDiscs_plus (𝔓 := (⟨A, σ, c w⟩ : EndPairs E)) h1) (isPairing_plus h2 hr hF)
  obtain ⟨H1, H2, H3⟩ := H.self_of_nhds
  have hG₀ := hG w₀ H1 H2
  have hK₀ := cylHyp_plus H3
  have hPd := hK₀.isPairing_dropAll hr hr1 K hG₀
  have hemem : (Sum.inl e : E ⊕ E) ∈ (((⟨A, σ, c w₀⟩ : EndPairs E).plus F).dropAll (⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ : CylFamily S E ι).plus K).A :=
    (EndPairs.mem_dropAll K).2 ⟨EndPairs.mem_plus_inl.2 he, fun i hi => ⟨fun h => (hne i hi).1 (Sum.inl_injective h), fun h => (hne i hi).2 (Sum.inl_injective h)⟩⟩
  have hc0 : (((⟨A, σ, c w₀⟩ : EndPairs E).plus F).dropAll (⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ : CylFamily S E ι).plus K).c (Sum.inl e) = 0 := by
    rw [← hPd.c_σ _ hemem]
    rcases h : (((⟨A, σ, c w₀⟩ : EndPairs E).plus F).dropAll (⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ : CylFamily S E ι).plus K).σ (Sum.inl e) with e' | f
    · exact absurd ⟨hemem, e', h⟩ hnp
    · exact EndPairs.dropAll_zero K hr hr1 hG₀ hK₀ _ rfl
  have huniq : ∀ x ∈ (((⟨A, σ, c w₀⟩ : EndPairs E).plus F).dropAll (⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ : CylFamily S E ι).plus K).A, (Sum.inl p₀ : PlusDisc S E) ∈ (𝔇 w₀).plus.D x → x = Sum.inl e := fun x hx h =>
    hG₀.discs.disj _ ((EndPairs.mem_dropAll K).1 hx).1 _ (EndPairs.mem_plus_inl.2 he) _ h (inl_mem_plusD.2 hp)
  have hd : (Sum.inl p₀ : PlusDisc S E) ∈ (((⟨A, σ, c w₀⟩ : EndPairs E).plus F).dropAll (⟨C, e₁, e₂, g₁ w₀, g₂ w₀, s⟩ : CylFamily S E ι).plus K).dom (𝔇 w₀).plus r (plusSet univ F \ ⋃ i ∈ K, Sum.inl '' C i) := by
    refine ⟨⟨inl_mem_plusSet.2 trivial, fun h => ?_⟩, fun x hx hcx hxp => absurd (huniq x hx hxp ▸ hc0) hcx⟩
    obtain ⟨i, hi, q, hq, h1⟩ := mem_iUnion₂.1 h
    obtain rfl := Sum.inl_injective h1
    exact disjoint_left.1 (H3.off i hi e he (hne i hi).1 (hne i hi).2) hp hq
  have hUo : IsOpen (plusSet univ F : Set (PlusDisc S E)) := (isOpenMap_inl _ isOpen_univ).union (isOpenMap_inr _ ((isOpen_discrete F).preimage continuous_fst))
  obtain ⟨n, a1, ⟨q₀, a2⟩, a3, a4, a5⟩ := CylHyp.exists_cont_rep (W := W) (G := range Sum.inl) (𝔇 := fun w => (𝔇 w).plus) hr hr1 (C := fun i => (Sum.inl '' C i : Set (PlusDisc S E))) (e₁ := fun i => Sum.inl (e₁ i)) (e₂ := fun i => Sum.inl (e₂ i)) (g₁ := fun w i t => Sum.inl (g₁ w i t))
    (g₂ := fun w i t => Sum.inl (g₂ w i t)) (s := s) K (U := plusSet univ F) (A := ((⟨A, σ, c w₀⟩ : EndPairs E).plus F).A) (σ := ((⟨A, σ, c w₀⟩ : EndPairs E).plus F).σ) (c := fun w => ((⟨A, σ, c w⟩ : EndPairs E).plus F).c) (Θ := fun w => ((⟨A, σ, c w⟩ : EndPairs E).plus F).cls (𝔇 w).plus r) (R := fun w => _)
    (H.mono fun w h => ⟨hG w h.1 h.2.1, cylHyp_plus h.2.2⟩) hUo (fun i hi => isClosedMap_inl _ (hC i hi)) P.plus (fun i hi t => ⟨continuous_inl.continuousAt.comp (hg₁ i hi t), mem_range_self _⟩) (fun i hi t => ⟨continuous_inl.continuousAt.comp (hg₂ i hi t), mem_range_self _⟩)
    (Sum.inl p₀) (mem_range_self _) hd (fun x hx h => by obtain rfl := huniq x hx h; exact h0)
  let col : PlusDisc S E → S := Sum.elim id fun _ => p₀
  have hcol : Continuous col := continuous_id.sumElim continuous_const
  have hι : ContinuousAt (fun x : W × S => (x.1, (Sum.inl x.2 : PlusDisc S E))) (w₀, p₀) := continuousAt_fst.prodMk (continuous_inl.continuousAt.comp continuousAt_snd)
  have hn : ContinuousAt (fun x : W × S => n (x.1, Sum.inl x.2)) (w₀, p₀) := ContinuousAt.comp (g := n) (f := fun x : W × S => (x.1, (Sum.inl x.2 : PlusDisc S E))) a1 hι
  have e0 : col (n (w₀, Sum.inl p₀)) = q₀ := congrArg col a2.symm
  refine ⟨fun x => col (n (x.1, Sum.inl x.2)), hcol.continuousAt.comp hn, ?_, ?_, ?_⟩
  · intro e' he' h
    change (𝔇 w₀).h e' (col (n (w₀, Sum.inl p₀))) ≠ 0
    change col (n (w₀, Sum.inl p₀)) ∈ _ at h
    rw [e0] at h ⊢
    have := a3 (Sum.inl e') (EndPairs.mem_plus_inl.2 he') (a2 ▸ inl_mem_plusD.2 h)
    rwa [← a2] at this
  · change col (n (w₀, Sum.inl p₀)) = _ ∨ col (n (w₀, Sum.inl p₀)) ∈ _
    rw [e0]
    rcases a4 with h | h
    · exact Or.inl (Sum.inl_injective (a2.trans h))
    · obtain ⟨i, hi, q, hq, h1⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨i, hi, Sum.inl_injective (h1.trans a2.symm) ▸ hq⟩)
  · have hro : ∀ᶠ x : W × S in 𝓝 (w₀, p₀), n (x.1, Sum.inl x.2) ∈ range (Sum.inl : S → PlusDisc S E) := hn.eventually (isOpen_range_inl.mem_nhds ⟨q₀, a2⟩)
    filter_upwards [hι.eventually a5, hro] with x ⟨h1, h2⟩ ⟨q, hq⟩
    have e1 : col (n (x.1, Sum.inl x.2)) = q := congrArg col hq.symm
    simp only [e1]
    rw [← hq] at h1 h2
    refine ⟨(inl_mem_dom_plus hF).1 h1, fun p' hp' => ?_⟩
    have h3 : (Sum.inl p' : PlusDisc S E) ∈ ((⟨A, σ, c x.1⟩ : EndPairs E).plus F).cls (𝔇 x.1).plus r (Sum.inl p') := Or.inl rfl
    have h4 : (Sum.inl p' : PlusDisc S E) ∈ ((⟨A, σ, c x.1⟩ : EndPairs E).plus F).cls (𝔇 x.1).plus r (Sum.inl q) := by
      rw [show ((⟨A, σ, c x.1⟩ : EndPairs E).plus F).cls (𝔇 x.1).plus r (Sum.inl q) = _ from h2.trans (congrArg _ hp')]
      exact h3
    rcases h4 with h4 | ⟨e' | f, he', b1, ⟨b2, b3⟩, ⟨b4, b5⟩, b6⟩
    · exact Or.inl (Sum.inl_injective h4)
    · have h5 : e' ∉ F := fun h => b1 (EndPairs.plus_c_free h)
      rw [EndPairs.plus_c h5] at b1 b6
      rw [EndPairs.plus_σ h5] at b4 b5 b6
      exact Or.inr ⟨e', (EndPairs.mem_plus_inl.1 he').resolve_right h5, b1, ⟨inl_mem_plusD.1 b2, b3⟩, ⟨inl_mem_plusD.1 b4, b5⟩, b6⟩
    · exact absurd rfl b1

end Free

end SFT
