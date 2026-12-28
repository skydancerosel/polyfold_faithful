import SFT.Compactness.NeckSurgery

/-!
# The limit data of a sequence of curves

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  Surfaces `Y_n` with maps `(a_n, u_n)` to `ℝ × Q` and with measures `ν_n` (the `ω`-area) are presented as glued surfaces of a
noded surface `X`.  Off the nodal points and the marked points the maps converge with all derivatives, after a shift of `a_n` on each component of `X`, and no area is lost in the necks.  The shape of the maps on the necks is not part of the data.  The
data do not depend on the presentation, and they are preserved if an unstable sphere without area is removed and if a sphere is put in at a given depth of a neck.  The punctures are among the marked points.  The statements and the proofs are ours.

* **`LimitData D a u ν σ a₀ u₀`**: the shifts `σ_n`, the limits `a₀, u₀`, and no loss of area in the necks.
* `LimitData.comp`: subsequences.  `LimitData.of_closeTo`: another presentation.
* **`LimitData.of_detaches`**, **`LimitData.exists_detaches`**: the removal of a sphere at a nodal point or at a marked point.
* **`LimitData.attach`**: the insertion of a sphere on which the rescaled maps converge.
* `constSeq`, `LimitData.const`: the constant sequence.
* `LimitData.const_attach`, `LimitData.exists_const_detaches`: an example for the hypotheses of the insertion and of the removal, a sphere which is put in at a marked point of a constant sequence and is removed again.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {m : ℕ} {Y : ℕ → NodalSurface m} [∀ n, MeasurableSpace (Y n).S]
variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]

/-- **The limit data**: `a_n - σ_n → a₀` and `u_n → u₀` with all derivatives, locally uniformly off the nodal points and the marked points; the shifts `σ_n` are constant on the components of `X`; no `ν`-area is lost in the necks. -/
structure LimitData (D : GluedSeq Y) (a : ∀ n, (Y n).S → ℝ) (u : ∀ n, (Y n).S → Q) (ν : ∀ n, Measure (Y n).S) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) : Prop where
  shift : ∀ n, IsLocallyConstant (σ n)
  conv_a : ∀ p, p ∉ nodalPts D.X → p ∉ range D.X.marked → SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₀ p
  conv_u : ∀ p, p ∉ nodalPts D.X → p ∉ range D.X.marked → SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₀ p
  necks : NoNeckLoss D ν

variable {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S}

/-- Subsequences. -/
theorem LimitData.comp {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LimitData (E := E) (D.comp hφ) (fun n => a (φ n)) (fun n => u (φ n)) (fun n => ν (φ n)) (fun n => σ (φ n)) a₀ u₀ where
  shift n := h.shift (φ n)
  conv_a p h1 h2 := (h.conv_a p h1 h2).comp_index hφ.tendsto_atTop
  conv_u p h1 h2 := (h.conv_u p h1 h2).comp_index hφ.tendsto_atTop
  necks := ⟨fun y => LimMass.comp (h.necks.node y) hφ.tendsto_atTop, fun i χ hχ => LimMass.comp (h.necks.marked i χ hχ) hφ.tendsto_atTop⟩

/-! ## 1. Another presentation -/

section CloseTo

variable {X : NodalSurface m} {P P₁ : GluedPresentation X Y} {σ : ℕ → X.S → ℝ} {a₀ : X.S → ℝ} {u₀ : X.S → Q}

/-- **The data do not depend on the presentation**; the shifts and the limits are the same. -/
theorem LimitData.of_closeTo (h : LimitData (E := E) P.toGluedSeq a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) (hc : P.CloseTo P₁) : LimitData (E := E) P₁.toGluedSeq a u ν σ a₀ u₀ where
  shift := h.shift
  conv_a p h1 h2 := by
    obtain ⟨G, hG, hG'⟩ := hc.exists_smooth h1
    have h3 := SmoothConvAt.comp (g := fun q => q) (f₂ := fun n q => a n (P.toY n q) - σ n q) (h.conv_a p h1 h2) hG
    refine h3.congr ?_ .rfl
    have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
    have hW : connectedComponent p ∈ 𝓝 p := isOpen_connectedComponent.mem_nhds mem_connectedComponent
    filter_upwards [hG', hG.tendsto.eventually hW, tendsto_snd.eventually hW] with z e1 e2 e3
    have e4 : σ z.1 (G z.1 z.2) = σ z.1 z.2 := (h.shift z.1).apply_eq_of_isPreconnected isPreconnected_connectedComponent e2 e3
    change a z.1 (P₁.toY z.1 z.2) - σ z.1 z.2 = a z.1 (P.toY z.1 (G z.1 z.2)) - σ z.1 (G z.1 z.2)
    rw [e1, e4]
  conv_u p h1 h2 := hc.smoothConvAt h1 (h.conv_u p h1 h2)
  necks := h.necks.of_closeTo hν hc

end CloseTo

/-! ## 2. Removal of a sphere -/

section Detach

variable {X : NodalSurface m} {x : X.S}

/-- Off the point `x` the maps converge. -/
private theorem conv_detaches {E' Q' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q'] [ChartedSpace E' Q'] {P : GluedPresentation (attach X x) Y} {R : GluedPresentation X Y} (hd : P.Detaches R) {f : ∀ n, (Y n).S → X.S ⊕ S2 → Q'}
    {W : X.S ⊕ S2 → Q'} {q : X.S} (hn : (Sum.inl q : X.S ⊕ S2) ∉ nodalPts (attach X x)) (hc : SmoothConvAt E2 E' atTop (fun n p => f n (P.toY n p) p) W (Sum.inl q : X.S ⊕ S2)) :
    SmoothConvAt E2 E' atTop (fun n p => f n (R.toY n p) (Sum.inl p)) (fun p => W (Sum.inl p)) q := by
  have h1 : SmoothConvAt E2 E2 atTop (fun _ : ℕ => (Sum.inl : X.S → X.S ⊕ S2)) Sum.inl q := smoothConvAt_const (Eventually.of_forall fun _ => contMDiff_sumInl.contMDiffAt)
  have h2 := SmoothConvAt.comp (f := fun _ => (Sum.inl : X.S → X.S ⊕ S2)) (g := Sum.inl) (f₂ := fun n p => f n (P.toY n p) p) hc h1
  refine h2.congr ?_ .rfl
  have h3 : Tendsto (fun z : ℕ × X.S => (z.1, (Sum.inl z.2 : X.S ⊕ S2))) (atTop ×ˢ 𝓝 q) (atTop ×ˢ 𝓝 (Sum.inl q)) := tendsto_id.prodMap (continuous_inl.tendsto q)
  filter_upwards [h3.eventually (P.eventually_mem_dom hn)] with z hz
  exact congrArg (fun y => f z.1 y (Sum.inl z.2)) (hd z.1 z.2 hz).2

/-- **Removal of a sphere at a nodal point or a marked point.**  The area of the sphere without its special points tends to `0`, locally.  The shifts and the limits are the restrictions to `X`. -/
theorem LimitData.of_detaches {P : GluedPresentation (attach X x) Y} {R : GluedPresentation X Y} {σ : ℕ → X.S ⊕ S2 → ℝ} {a₀ : X.S ⊕ S2 → ℝ} {u₀ : X.S ⊕ S2 → Q} (h : LimitData (E := E) P.toGluedSeq a u ν σ a₀ u₀) (hd : P.Detaches R)
    (hx : x ∈ nodalPts X ∨ x ∈ range X.marked)
    (hS : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (attach X x) → (Sum.inr s : X.S ⊕ S2) ∉ range (attach X x).marked → ∃ O ∈ 𝓝 s, Tendsto (fun n => ν n ((fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0))
    (hν : ∀ n y, ν n {y} = 0) : LimitData (E := E) R.toGluedSeq a u ν (fun n q => σ n (Sum.inl q)) (fun q => a₀ (Sum.inl q)) (fun q => u₀ (Sum.inl q)) := by
  have key : ∀ q : X.S, q ∉ nodalPts X → q ∉ range X.marked → (Sum.inl q : X.S ⊕ S2) ∉ nodalPts (attach X x) ∧ (Sum.inl q : X.S ⊕ S2) ∉ range (attach X x).marked := fun q h1 h2 => by
    have hqx : q ≠ x := fun e => hx.elim (fun h => h1 (e ▸ h)) fun h => h2 (e ▸ h)
    refine ⟨fun h3 => (inl_mem_nodalPts_iff.1 h3).elim hqx h1, fun ⟨i, hi⟩ => ?_⟩
    change attachPt X x (X.marked i) = _ at hi
    by_cases h4 : X.marked i = x
    · rw [h4, attachPt_self] at hi; exact Sum.inr_ne_inl hi
    · rw [attachPt_of_ne h4] at hi; exact h2 ⟨i, Sum.inl_injective hi⟩
  refine ⟨fun n => (h.shift n).comp_continuous continuous_inl, fun q h1 h2 => ?_, fun q h1 h2 => ?_, h.necks.of_detaches hd hS hν⟩
  · exact conv_detaches hd (f := fun n y p => a n y - σ n p) (key q h1 h2).1 (h.conv_a _ (key q h1 h2).1 (key q h1 h2).2)
  · exact conv_detaches hd (f := fun n y _ => u n y) (key q h1 h2).1 (h.conv_u _ (key q h1 h2).1 (key q h1 h2).2)

/-- **A sphere without area can be removed at a resolved node**, `x` a nodal point or a marked point: for large `n` the surfaces are glued surfaces of `X`, with limit data given by the restriction to `X`. -/
theorem LimitData.exists_detaches (P : GluedPresentation (attach X x) Y) (h0 : ∀ n, (P.c n).at' (nodeBase X x) ≠ 0) {σ : ℕ → X.S ⊕ S2 → ℝ} {a₀ : X.S ⊕ S2 → ℝ} {u₀ : X.S ⊕ S2 → Q} (h : LimitData (E := E) P.toGluedSeq a u ν σ a₀ u₀)
    (hx : x ∈ nodalPts X ∨ x ∈ range X.marked)
    (hS : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (attach X x) → (Sum.inr s : X.S ⊕ S2) ∉ range (attach X x).marked → ∃ O ∈ 𝓝 s, Tendsto (fun n => ν n ((fun s => P.toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0))
    (hν : ∀ n y, ν n {y} = 0) : ∃ (N : ℕ) (R : GluedPresentation X fun n => Y (n + N)),
      LimitData (E := E) R.toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n q => σ (n + N) (Sum.inl q)) (fun q => a₀ (Sum.inl q)) (fun q => u₀ (Sum.inl q)) := by
  obtain ⟨N, P₁, R, ψ, hc, hd, -, -⟩ := P.exists_detaches h0
  have h1 : LimitData (E := E) (P.shift N).toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n => σ (n + N)) a₀ u₀ := h.comp (φ := fun n => n + N) (fun _ _ h => Nat.add_lt_add_right h N)
  refine ⟨N, R, (h1.of_closeTo (fun n => hν (n + N)) hc).of_detaches hd hx (fun s hs hs' => ?_) fun n => hν (n + N)⟩
  -- the area on the sphere, read in the second presentation
  obtain ⟨O, hO, hOt⟩ := hS s hs hs'
  obtain ⟨F, hF, hF'⟩ := hc.symm _ hs
  have hO' : (Sum.inr '' O : Set (X.S ⊕ S2)) ∈ 𝓝 (Sum.inr s) := isOpenMap_inr.image_mem_nhds hO
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 ((hF.eventually hO').and hF')
  refine ⟨Sum.inr ⁻¹' {p | B p}, continuous_inr.continuousAt.preimage_mem_nhds hB, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hOt.comp (tendsto_add_atTop_nat N)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hA] with n hn
  refine measure_mono ?_
  rintro _ ⟨s', hs', rfl⟩
  obtain ⟨⟨s₁, hs₁, e1⟩, e2⟩ := hAB hn hs'
  refine ⟨s₁, hs₁, ?_⟩
  dsimp only at e1 e2 ⊢
  rw [e1]; exact e2

end Detach

/-! ## 3. Insertion of a sphere -/

section Attach

variable (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} (l : SphereScale) (h : AttachDisk D.𝒟 x ψ)
  (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n)
  (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

private theorem conv_attach_inl {E' Q' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q'] [ChartedSpace E' Q'] {f : ∀ n, (Y n).S → D.X.S → Q'} {W : D.X.S → Q'} {V : S2 → Q'} {g : ℕ → D.X.S ⊕ S2 → Q'} {q : D.X.S}
    (hn : (Sum.inl q : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x)) (hc' : SmoothConvAt E2 E' atTop (fun n p => f n (D.toY n p) p) W q) (hg : ∀ n p, g n (Sum.inl p) = f n ((D.attach l h hk r hr hr2 hc hr0 har).toY n (Sum.inl p : D.X.S ⊕ S2)) p) :
    SmoothConvAt E2 E' atTop g (Sum.elim W V) (Sum.inl q : D.X.S ⊕ S2) := by
  have h1 : SmoothConvAt E2 E2 atTop (fun _ : ℕ => (Sum.elim id fun _ => x : D.X.S ⊕ S2 → D.X.S)) (Sum.elim id fun _ => x) (Sum.inl q : D.X.S ⊕ S2) :=
    smoothConvAt_const (Eventually.of_forall fun _ => (ContMDiff.sumElim contMDiff_id contMDiff_const).contMDiffAt)
  have h0 : range (Sum.inl : D.X.S → D.X.S ⊕ S2) ∈ 𝓝 (Sum.inl q : D.X.S ⊕ S2) := isOpen_range_inl.mem_nhds ⟨_, rfl⟩
  refine (SmoothConvAt.comp (f₂ := fun n p => f n (D.toY n p) p) (g₂ := W) hc' h1).congr ?_ ?_
  · have h3 : ∀ᶠ z : ℕ × (D.X.S ⊕ S2) in atTop ×ˢ 𝓝 (Sum.inl q), z.2 ∈ range (Sum.inl : D.X.S → D.X.S ⊕ S2) := tendsto_snd.eventually h0
    filter_upwards [h3, (D.attach l h hk r hr hr2 hc hr0 har).eventually_mem_dom hn] with ⟨n, z⟩ ⟨q', hq'⟩ hz
    dsimp only at hq' hz ⊢
    subst hq'
    rw [hg, toY_attach_inl D l h hk r hr hr2 hc hr0 har hz]; rfl
  · filter_upwards [h0] with z ⟨q', hq'⟩
    subst hq'; rfl

private theorem conv_attach_inr {E' Q' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q'] [ChartedSpace E' Q'] {f : ∀ n, (Y n).S → Q'} {W : D.X.S → Q'} {V : S2 → Q'} {g : ℕ → D.X.S ⊕ S2 → Q'} {s : S2}
    (hn : (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x)) (hc' : SmoothConvAt E2 E' atTop (fun n s => f n (D.toY n (ψ.symm (r n * zetaS s)))) V s) (hg : ∀ n p, g n (Sum.inr p) = f n ((D.attach l h hk r hr hr2 hc hr0 har).toY n (Sum.inr p : D.X.S ⊕ S2))) :
    SmoothConvAt E2 E' atTop g (Sum.elim W V) (Sum.inr s : D.X.S ⊕ S2) := by
  have h1 : SmoothConvAt E2 E2 atTop (fun _ : ℕ => (Sum.elim (fun _ => s) id : D.X.S ⊕ S2 → S2)) (Sum.elim (fun _ => s) id) (Sum.inr s : D.X.S ⊕ S2) :=
    smoothConvAt_const (Eventually.of_forall fun _ => (ContMDiff.sumElim contMDiff_const contMDiff_id).contMDiffAt)
  have h0 : range (Sum.inr : S2 → D.X.S ⊕ S2) ∈ 𝓝 (Sum.inr s : D.X.S ⊕ S2) := isOpen_range_inr.mem_nhds ⟨_, rfl⟩
  refine (SmoothConvAt.comp (f₂ := fun n s => f n (D.toY n (ψ.symm (r n * zetaS s)))) (g₂ := V) hc' h1).congr ?_ ?_
  · have h3 : ∀ᶠ z : ℕ × (D.X.S ⊕ S2) in atTop ×ˢ 𝓝 (Sum.inr s), z.2 ∈ range (Sum.inr : S2 → D.X.S ⊕ S2) := tendsto_snd.eventually h0
    filter_upwards [h3, (D.attach l h hk r hr hr2 hc hr0 har).eventually_mem_dom hn] with ⟨n, z⟩ ⟨q', hq'⟩ hz
    dsimp only at hq' hz ⊢
    subst hq'
    rw [hg, toY_attach_inr D l h hk r hr hr2 hc hr0 har hz]; rfl
  · filter_upwards [h0] with z ⟨q', hq'⟩
    subst hq'; rfl

/-- **Insertion of a sphere** at the depth `r_n` of the neck at `x`, a nodal point or a marked point.  On the sphere the shift is `τ_n`, and the hypothesis is that the rescaled maps `ζ ↦ (a_n - τ_n, u_n)(r_n ζ)` converge for `ζ ≠ 0, ∞`. -/
theorem LimitData.attach {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (hD : LimitData (E := E) D a u ν σ a₀ u₀) (hx : x ∈ nodalPts D.X ∨ x ∈ range D.X.marked) (hν : ∀ n y, ν n {y} = 0) {τ : ℕ → ℝ} {b : S2 → ℝ} {w : S2 → Q}
    (hb : ∀ s, s ≠ inftyS → s ≠ zeroS → SmoothConvAt E2 ℝ atTop (fun n s => a n (D.toY n (ψ.symm (r n * zetaS s))) - τ n) b s)
    (hw : ∀ s, s ≠ inftyS → s ≠ zeroS → SmoothConvAt E2 E atTop (fun n s => u n (D.toY n (ψ.symm (r n * zetaS s)))) w s) :
    LimitData (E := E) (D.attach l h hk r hr hr2 hc hr0 har) a u ν (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w : D.X.S ⊕ S2 → Q) := by
  have key : ∀ q : D.X.S, (Sum.inl q : D.X.S ⊕ S2) ∉ nodalPts (General.attach D.X x) → (Sum.inl q : D.X.S ⊕ S2) ∉ range (General.attach D.X x).marked → q ∉ nodalPts D.X ∧ q ∉ range D.X.marked := fun q h1 h2 => by
    have h3 : ¬(q = x ∨ q ∈ nodalPts D.X) := fun h => h1 (inl_mem_nodalPts_iff.2 h)
    exact ⟨fun h => h3 (Or.inr h), fun ⟨i, hi⟩ => h2 ⟨i, (attachPt_of_ne fun e => h3 (Or.inl (hi.symm.trans e))).trans (congrArg _ hi)⟩⟩
  have key' : ∀ s : S2, (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (General.attach D.X x) → (Sum.inr s : D.X.S ⊕ S2) ∉ range (General.attach D.X x).marked → s ≠ inftyS ∧ s ≠ zeroS := fun s h1 h2 => by
    refine ⟨fun h => h1 (inr_mem_nodalPts_iff.2 (Or.inl h)), fun h => ?_⟩
    rcases hx with hx | ⟨i, hi⟩
    · exact h1 (inr_mem_nodalPts_iff.2 (Or.inr ⟨h, hx⟩))
    · refine h2 ⟨i, ?_⟩
      change attachPt D.X x (D.X.marked i) = _
      rw [hi, attachPt_self, h]
  refine ⟨fun n => ?_, ?_, ?_, hD.necks.attach D l h hk r hr hr2 hc hr0 har hx hν⟩
  · intro s
    exact isOpen_sum_iff.2 ⟨hD.shift n s, (IsLocallyConstant.const (τ n)) s⟩
  · rintro (q | s) h1 h2
    · exact conv_attach_inl D l h hk r hr hr2 hc hr0 har h1 (f := fun n y p => a n y - σ n p) (hD.conv_a q (key q h1 h2).1 (key q h1 h2).2) fun _ _ => rfl
    · exact conv_attach_inr D l h hk r hr hr2 hc hr0 har h1 (f := fun n y => a n y - τ n) (hb s (key' s h1 h2).1 (key' s h1 h2).2) fun _ _ => rfl
  · rintro (q | s) h1 h2
    · exact conv_attach_inl D l h hk r hr hr2 hc hr0 har h1 (f := fun n y _ => u n y) (hD.conv_u q (key q h1 h2).1 (key q h1 h2).2) fun _ _ => rfl
    · exact conv_attach_inr D l h hk r hr hr2 hc hr0 har h1 (f := fun n y => u n y) (hw s (key' s h1 h2).1 (key' s h1 h2).2) fun _ _ => rfl

end Attach

/-! ## 4. The constant sequence -/

section Const

variable {X : NodalSurface m}

/-- The constant sequence `X, X, …`, with the parameters `0`. -/
def constSeq (𝒟 : SmallDiskStructure X) : GluedSeq fun _ : ℕ => X where
  X := X
  𝒟 := 𝒟
  c _ := 0
  k _ := X.j
  agrees _ := fun _ _ _ => rfl
  iso _ := (SmallDiskStructure.glueZeroIso (𝒟 := 𝒟) (k := X.j) fun _ _ _ => rfl).symm
  c_lim _ := tendsto_const_nhds
  k_lim := tendsto_const_nhds

theorem constSeq_toY (𝒟 : SmallDiskStructure X) (n : ℕ) (p : X.S) : (constSeq 𝒟).toY n p = p :=
  (SmallDiskStructure.glueZeroIso (𝒟 := 𝒟) (k := X.j) fun _ _ _ => rfl).φ.symm_apply_apply p

variable [MeasurableSpace X.S] [BorelSpace X.S]

/-- The punctured discs shrink. -/
theorem noLossAt_constSeq (𝒟 : SmallDiskStructure X) {μ : Measure X.S} [IsFiniteMeasure μ] {x : X.S} {χ : OpenPartialHomeomorph X.S ℂ} (hχ : AttachDisk 𝒟 x χ) (h0 : μ {x} = 0) : NoLossAt (constSeq 𝒟) (fun _ => μ) x χ := LimMass.zero_of fun c hc => by
  have : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  have : TopologicalSpace.MetrizableSpace X.S := TopologicalSpace.metrizableSpace_of_t3_secondCountable X.S
  have h1 : ∃ O ∈ 𝓝 x, μ O < c := by
    obtain ⟨O, hO1, hO2, hO3⟩ := (({x} : Set X.S).exists_isOpen_lt_of_lt c (by rwa [h0]))
    exact ⟨O, hO2.mem_nhds (hO1 rfl), hO3⟩
  obtain ⟨O, hO, hOc⟩ := h1
  have hχ0 : Tendsto χ.symm (𝓝 0) (𝓝 x) := by
    have := (χ.continuousAt_symm (hχ.target (mem_closedBall_self zero_le_one))).tendsto
    rwa [hχ.symm_zero] at this
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (hχ0.eventually hO)
  refine ⟨r, hr, Eventually.of_forall fun n => (measure_mono ?_).trans_lt hOc⟩
  rintro _ ⟨w, hw, rfl⟩
  have h2 : χ.symm w ∈ O := hrB (mem_ball_zero_iff.2 hw.2)
  rwa [← constSeq_toY 𝒟 n (χ.symm w)] at h2

/-- **The constant sequence**: maps `(a, u)` which are smooth off the special points, with a finite measure without atoms, have limit data with the shifts `0`. -/
theorem LimitData.const [IsManifold 𝓘(ℝ, E) ∞ Q] (𝒟 : SmallDiskStructure X) {a : X.S → ℝ} {u : X.S → Q} {μ : Measure X.S} [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (ha : ∀ p, p ∉ nodalPts X → p ∉ range X.marked → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a p) (hu : ∀ p, p ∉ nodalPts X → p ∉ range X.marked → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u p) :
    LimitData (E := E) (constSeq 𝒟) (fun _ => a) (fun _ => u) (fun _ => μ) (fun _ _ => 0) a u := by
  have hev : ∀ p, p ∉ nodalPts X → p ∉ range X.marked → ∀ᶠ q in 𝓝 p, q ∉ nodalPts X ∧ q ∉ range X.marked := fun p h1 h2 =>
    inter_mem ((finite_nodalPts X).isClosed.isOpen_compl.mem_nhds h1) ((finite_range X.marked).isClosed.isOpen_compl.mem_nhds h2)
  refine ⟨fun _ => IsLocallyConstant.const 0, fun p h1 h2 => ?_, fun p h1 h2 => ?_, fun y => noLossAt_constSeq 𝒟 (attachDisk_nodal y) (hμ _), fun i χ hχ => noLossAt_constSeq 𝒟 hχ (hμ _)⟩
  · refine (smoothConvAt_const ((hev p h1 h2).mono fun q hq => ha q hq.1 hq.2)).congr (Eventually.of_forall fun z => ?_) .rfl
    rw [constSeq_toY, sub_zero]
  · refine (smoothConvAt_const ((hev p h1 h2).mono fun q hq => hu q hq.1 hq.2)).congr (Eventually.of_forall fun z => ?_) .rfl
    rw [constSeq_toY]

/-- The rescaled coordinate `r_n ζ` tends to `0` with all derivatives. -/
theorem smoothConvAt_scaled {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) {s : S2} (hs : s ≠ inftyS) : SmoothConvAt E2 ℂ atTop (fun n s => (r n : ℂ) * zetaS s) (fun _ => (0 : ℂ)) s := by
  have h1 : SmoothConvAt E2 ℂ (atTop : Filter ℕ) (fun _ => zetaS) zetaS s := smoothConvAt_const (by
    filter_upwards [zetaS.open_source.mem_nhds (mem_zetaS_source.2 hs)] with y hy using holChart_zetaS.smooth y hy)
  have hid : ContDiff ℝ ∞ (fun z : ℂ => z) := contDiff_id
  have h2 : PointJetConv ⊤ (atTop : Filter ℕ) (fun n (z : ℂ) => r n • z) (fun _ => (0 : ℂ)) (zetaS s) := by
    refine ⟨Eventually.of_forall fun p => (hid.const_smul _).contDiffAt, Eventually.of_forall fun _ => contDiffAt_const, fun i _ => ?_⟩
    have h3 : Tendsto (fun p : ℕ × ℂ => iteratedFDeriv ℝ i (fun z : ℂ => z) p.2) (atTop ×ˢ 𝓝 (zetaS s)) (𝓝 (iteratedFDeriv ℝ i (fun z : ℂ => z) (zetaS s))) :=
      ((hid.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).tendsto _).comp tendsto_snd
    have h4 := (hr0.comp tendsto_fst).smul h3
    have h5 : iteratedFDeriv ℝ i (fun _ : ℂ => (0 : ℂ)) (zetaS s) = 0 := by rw [iteratedFDeriv_fun_zero]; rfl
    rw [h5]
    rw [zero_smul] at h4
    refine h4.congr fun p => ?_
    exact (iteratedFDeriv_const_smul_apply (hid.contDiffAt.of_le (by exact_mod_cast le_top))).symm
  have h3 := SmoothConvAt.comp (f := fun _ => zetaS) (g := zetaS) (f₂ := fun n (z : ℂ) => r n • z) (g₂ := fun _ => (0 : ℂ)) (smoothConvAt_iff_pointJetConv.2 h2) h1
  exact h3.congr (Eventually.of_forall fun p => (Complex.real_smul).symm) .rfl

section Example

variable [IsManifold 𝓘(ℝ, E) ∞ Q] (𝒟 : SmallDiskStructure X) (i : Fin m) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : AttachDisk 𝒟 (X.marked i) ψ) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr2 : ∀ n, r n < 1 / 2) (hr0 : Tendsto r atTop (𝓝 0))

include 𝒟 in
private theorem parAt_constSeq (n : ℕ) : ‖parAt (X.marked i) ((constSeq 𝒟).c n)‖ = 0 := (congrArg norm (parAt_of_notMem (GWMemoir.General.marked_not_mem_nodalPts i) _)).trans norm_zero

/-- A constant sequence, with a sphere put in at a marked point with the scales `r_n`. -/
def constAttach : GluedSeq fun _ : ℕ => X :=
  (constSeq 𝒟).attach (x := X.marked i) twoScale hψ (fun _ _ _ => rfl) r hr hr2 (fun n => ((congrArg (twoScale.1 * ·) (parAt_constSeq 𝒟 i n)).trans (mul_zero _)).trans_lt (hr n)) hr0
    (tendsto_const_nhds.congr fun n => ((congrArg (· / r n) (parAt_constSeq 𝒟 i n)).trans (zero_div _)).symm)

include hψ hr0 in
private theorem conv_scaled {E' Q' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q'] {f : X.S → Q'} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E') ∞ f) {s : S2} (hs : s ≠ inftyS) :
    SmoothConvAt E2 E' atTop (fun n s => f ((constSeq 𝒟).toY n (ψ.symm (r n * zetaS s)))) (fun _ => f (X.marked i)) s := by
  have h0 : (0 : ℂ) ∈ ψ.target := hψ.target (mem_closedBall_self zero_le_one)
  have h1 : SmoothConvAt ℂ E' (atTop : Filter ℕ) (fun _ z => f (ψ.symm z)) (fun z => f (ψ.symm z)) 0 := smoothConvAt_const (by
    filter_upwards [ψ.open_target.mem_nhds h0] with z hz using hf.contMDiffAt.comp z (hψ.hol.smooth_symm z hz))
  have h2 := SmoothConvAt.comp (f₂ := fun _ z => f (ψ.symm z)) (g₂ := fun z => f (ψ.symm z)) (f := fun n s => (r n : ℂ) * zetaS s) (g := fun _ => (0 : ℂ)) h1 (smoothConvAt_scaled hr0 hs)
  refine h2.congr (Eventually.of_forall fun p => congrArg f (constSeq_toY 𝒟 _ _)) (Eventually.of_forall fun _ => ?_)
  exact congrArg f hψ.symm_zero.symm

/-- **Example for the insertion**: a sphere at a marked point of a constant sequence. -/
theorem LimitData.const_attach {a : X.S → ℝ} {u : X.S → Q} {μ : Measure X.S} [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} = 0) (ha : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    LimitData (E := E) (constAttach 𝒟 i hψ hr hr2 hr0) (fun _ => a) (fun _ => u) (fun _ => μ) (fun _ => (Sum.elim (fun _ => 0) fun _ => 0 : X.S ⊕ S2 → ℝ)) (Sum.elim a fun _ => a (X.marked i) : X.S ⊕ S2 → ℝ)
      (Sum.elim u fun _ => u (X.marked i) : X.S ⊕ S2 → Q) := by
  have h := LimitData.const (E := E) 𝒟 (a := a) (u := u) hμ (fun p _ _ => ha.contMDiffAt) fun p _ _ => hu.contMDiffAt
  refine h.attach _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨i, rfl⟩) (fun _ => hμ) (fun s hs _ => ?_) fun s hs _ => conv_scaled 𝒟 i hψ hr0 hu hs
  exact (conv_scaled 𝒟 i hψ hr0 ha hs).congr (Eventually.of_forall fun p => sub_zero _) .rfl

/-- **Example for the removal**: the sphere is removed again. -/
theorem LimitData.exists_const_detaches {a : X.S → ℝ} {u : X.S → Q} {μ : Measure X.S} [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} = 0) (ha : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ∃ R : GluedPresentation X fun _ : ℕ => X, (∀ n, ((constAttach 𝒟 i hψ hr hr2 hr0).c n).at' (nodeBase X (X.marked i)) ≠ 0) ∧ LimitData (E := E) R.toGluedSeq (fun _ => a) (fun _ => u) (fun _ => μ) (fun _ _ => 0) a u := by
  have h0 : ∀ n, ((constAttach 𝒟 i hψ hr hr2 hr0).c n).at' (nodeBase X (X.marked i)) ≠ 0 := fun n h1 => by
    have h2 := (attachPar_base (x := X.marked i) (l := twoScale) (c := (constSeq 𝒟).c n) (hr := hr n) (hr2 := hr2 n) (hc := ((congrArg (twoScale.1 * ·) (parAt_constSeq 𝒟 i n)).trans (mul_zero _)).trans_lt (hr n))).symm.trans h1
    exact (hr n).ne' (by exact_mod_cast (mul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hS : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (General.attach X (X.marked i)) → (Sum.inr s : X.S ⊕ S2) ∉ range (General.attach X (X.marked i)).marked →
      ∃ O ∈ 𝓝 s, Tendsto (fun n => μ ((fun s => (constAttach 𝒟 i hψ hr hr2 hr0).toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0) := fun s hs hs' => by
    -- the images of the compact parts of the sphere shrink to the marked point
    have hs1 : s ≠ inftyS := fun h => hs (inr_mem_nodalPts_iff.2 (Or.inl h))
    have hdom : ∀ᶠ z : ℕ × S2 in atTop ×ˢ 𝓝 s, (Sum.inr z.2 : X.S ⊕ S2) ∈ (constAttach 𝒟 i hψ hr hr2 hr0).𝒟.dom ((constAttach 𝒟 i hψ hr hr2 hr0).c z.1) :=
      ((tendsto_id.prodMap (continuous_inr.tendsto s) : Tendsto (Prod.map id (Sum.inr : S2 → X.S ⊕ S2)) ((atTop : Filter ℕ) ×ˢ 𝓝 s) (atTop ×ˢ 𝓝 (Sum.inr s)))).eventually ((constAttach 𝒟 i hψ hr hr2 hr0).eventually_mem_dom hs)
    have h1 : Tendsto (fun z : ℕ × S2 => ψ.symm (r z.1 * zetaS z.2)) (atTop ×ˢ 𝓝 s) (𝓝 (X.marked i)) := by
      have h2 := (ψ.continuousAt_symm (hψ.target (mem_closedBall_self zero_le_one))).tendsto
      rw [hψ.symm_zero] at h2
      exact h2.comp (smoothConvAt_scaled hr0 hs1).tendsto
    have : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
    have : TopologicalSpace.MetrizableSpace X.S := TopologicalSpace.metrizableSpace_of_t3_secondCountable X.S
    -- a neighbourhood on which the images converge
    have hK : ∃ K ∈ 𝓝 s, IsCompact K ∧ ∀ᶠ n in atTop, ∀ s' ∈ K, (Sum.inr s' : X.S ⊕ S2) ∈ (constAttach 𝒟 i hψ hr hr2 hr0).𝒟.dom ((constAttach 𝒟 i hψ hr hr2 hr0).c n) ∧ s' ≠ inftyS := by
      obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hdom
      obtain ⟨K, hK, hKB, hKc⟩ := local_compact_nhds (inter_mem hB (isOpen_ne.mem_nhds hs1))
      exact ⟨K, hK, hKc, hA.mono fun n hn s' hs' => ⟨hAB hn (hKB hs').1, (hKB hs').2⟩⟩
    obtain ⟨K, hK, hKc, hKd⟩ := hK
    refine ⟨K, hK, ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
    obtain ⟨O, hO1, hO2, hO3⟩ := ({X.marked i} : Set X.S).exists_isOpen_lt_of_lt ε (by rwa [hμ])
    have h3 : ∀ᶠ n in atTop, ∀ s' ∈ K, ψ.symm (r n * zetaS s') ∈ O := by
      have h4 : ∀ s' ∈ K, ∃ V ∈ 𝓝 s', ∀ᶠ n in atTop, ∀ t ∈ V, s' ≠ inftyS → ψ.symm (r n * zetaS t) ∈ O := fun s' _ => by
        by_cases h5 : s' = inftyS
        · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ h => absurd h5 h⟩
        have h2 := (ψ.continuousAt_symm (hψ.target (mem_closedBall_self zero_le_one))).tendsto
        rw [hψ.symm_zero] at h2
        obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 ((h2.comp (smoothConvAt_scaled hr0 h5).tendsto).eventually (hO2.mem_nhds (hO1 rfl)))
        exact ⟨{t | B t}, hB, hA.mono fun n hn t ht _ => hAB hn ht⟩
      choose! V hV hV' using h4
      obtain ⟨t, htK, htc⟩ := hKc.elim_nhds_subcover V hV
      filter_upwards [(Filter.eventually_all_finset t).2 fun s₀ hs₀ => hV' s₀ (htK s₀ hs₀), hKd] with n h6 h7 s' hs'
      obtain ⟨s₀, hs₀, h8⟩ := mem_iUnion₂.1 (htc hs')
      exact h6 s₀ hs₀ s' h8 (h7 s₀ (htK s₀ hs₀)).2
    filter_upwards [h3, hKd] with n h3 h4
    refine (measure_mono ?_).trans hO3.le
    rintro _ ⟨s', hs', rfl⟩
    have h5 : (constAttach 𝒟 i hψ hr hr2 hr0).toY n (Sum.inr s' : X.S ⊕ S2) = (constSeq 𝒟).toY n (ψ.symm (r n * zetaS s')) := toY_attach_inr (constSeq 𝒟) _ _ _ _ _ _ _ _ _ (h4 s' hs').1
    have h6 := h3 s' hs'
    rw [← constSeq_toY 𝒟 n (ψ.symm (r n * zetaS s'))] at h6
    exact (congrArg (· ∈ O) h5).mpr h6
  obtain ⟨-, R, hR⟩ := LimitData.exists_detaches (E := E) (x := X.marked i) (constAttach 𝒟 i hψ hr hr2 hr0).presentation h0 (LimitData.const_attach (E := E) 𝒟 i hψ hr hr2 hr0 hμ ha hu) (Or.inr ⟨i, rfl⟩) hS fun _ => hμ
  exact ⟨R, h0, hR⟩

end Example

end Const

end SFT.Compactness
