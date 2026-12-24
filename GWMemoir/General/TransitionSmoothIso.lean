import GWMemoir.General.TransitionNeckFactor
import GWMemoir.General.LiftedFormSmoothness

/-!
# Smooth families of isomorphisms between glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas 3.14–3.17.
Let `φ_t : S_{a(t)} → S'_{a'(t)}` be bijections with the inverses `ψ_t`, where `t` varies in a topological space and the
smoothness is measured by finitely many parameters `θ(t)`.

* `SmoothIsoAt`: near `t₀` the gluing parameters `a(t)`, `a'(t)` are smooth functions of `θ(t)`; the maps `φ_t` and
  `ψ_t` have smooth lifts near the points which are not nodal; and at the nodal points with parameter `0` they are of the
  form `NeckFactorAt` in the coordinates of the necks;
* `SmoothIsoAt.symm`, `SmoothIsoAt.comp_map`, `SmoothIsoAt.change`, `SmoothIsoAt.congr`, **`SmoothIsoAt.comp`**: inverses, maps into the
  parameters, change of `θ`, composition;
* **`SmoothIsoAt.exists_polar`**: the hypotheses of Theorem 5.1 in polar coordinates near the nodes;
* **`smoothIsoAt_of_core`**: a family over an open set of a finite-dimensional space, which is core-smooth at every
  parameter, is of this form, together with its inverses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
  {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-! ## 1. The lifts -/

section Lifts

variable {m n k : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {Z : NodalSurface k} {𝒟 : SmallDiskStructure X}
  {𝒟' : SmallDiskStructure Y} {𝒟'' : SmallDiskStructure Z}

/-- Change of the finitely many parameters by a smooth map. -/
theorem SmoothLiftsAt.change {θ : T → W} {θ' : T → W'} {π : W' → W} (hπ : ContDiff ℝ ∞ π)
    (hθ : ∀ t, θ t = π (θ' t)) {c : T → PlumbingPar X} {c' : T → PlumbingPar Y}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T} (h : SmoothLiftsAt 𝒟 𝒟' θ c c' f t₀) :
    SmoothLiftsAt 𝒟 𝒟' θ' c c' f t₀ := by
  obtain rfl : θ = fun t => π (θ' t) := funext hθ
  intro p₀ hp hn
  obtain ⟨F, h1, h2, h3⟩ := h p₀ hp hn
  have hm : ContMDiff (𝓘(ℝ, W').prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞ fun z : W' × X.S => (π z.1, z.2) :=
    (hπ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun z => F (π z.1, z.2), ?_, h2, h3⟩
  exact (hm.continuous.continuousAt (x := (θ' t₀, p₀)) |>.eventually h1).mono fun y hy =>
    ContMDiffAt.comp (g := F) (f := fun z : W' × X.S => (π z.1, z.2)) y hy hm.contMDiffAt

/-- **The composition of two families** `φ_t : S_{c(t)} → S'_{c'(t)}` and `φ'_t : S'_{c₂(t)} → S''_{c''(t)}` with
`c₂(t) = c'(t)`; the composition `χ_t` is described by representatives. -/
theorem SmoothLiftsAt.comp {θ : T → W} {θ' : T → W'} {c : T → PlumbingPar X} {c' c₂ : T → PlumbingPar Y}
    {c'' : T → PlumbingPar Z} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {g' : ∀ t, 𝒟'.Glued (c₂ t) → 𝒟''.Glued (c'' t)}
    {t₀ : T} (h : SmoothLiftsAt 𝒟 𝒟' θ c c' g t₀) (h' : SmoothLiftsAt 𝒟' 𝒟'' θ' c₂ c'' g' t₀)
    (hθ : ContinuousAt θ t₀) (hθ' : ContinuousAt θ' t₀) {χ : ∀ t, 𝒟.Glued (c t) → 𝒟''.Glued (c'' t)}
    (hc : ∀ᶠ t in 𝓝 t₀, c₂ t = c' t)
    (hχ : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ 𝒟.dom (c t), ∀ p' ∈ 𝒟'.dom (c' t), ∀ p'' ∈ 𝒟''.dom (c'' t),
      g t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) p' → g' t (𝒟'.proj (c₂ t) p') = 𝒟''.proj (c'' t) p'' →
        χ t (𝒟.proj (c t) p) = 𝒟''.proj (c'' t) p'')
    (hct : ContinuousAt c t₀) :
    SmoothLiftsAt 𝒟 𝒟'' (fun t => (θ t, θ' t)) c c'' χ t₀ := by
  intro p₀ hp hn
  obtain ⟨F, h1, h2, h3⟩ := h p₀ hp hn
  have hd : F (θ t₀, p₀) ∈ 𝒟'.dom (c₂ t₀) := by rw [hc.self_of_nhds]; exact h3.self_of_nhds.1
  obtain ⟨F', h1', h2', h3'⟩ := h' _ hd h2
  have hF : ContinuousAt F (θ t₀, p₀) := h1.self_of_nhds.continuousAt
  have t1 : Tendsto (fun z : (W × W') × X.S => (z.1.1, z.2)) (𝓝 ((θ t₀, θ' t₀), p₀)) (𝓝 (θ t₀, p₀)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
  have t2 : Tendsto (fun z : (W × W') × X.S => (z.1.2, F (z.1.1, z.2))) (𝓝 ((θ t₀, θ' t₀), p₀))
      (𝓝 (θ' t₀, F (θ t₀, p₀))) :=
    ((continuous_snd.comp continuous_fst).continuousAt (x := ((θ t₀, θ' t₀), p₀))).tendsto.prodMk_nhds
      (hF.tendsto.comp t1)
  have t3 : Tendsto (fun z : T × X.S => (θ z.1, z.2)) (𝓝 (t₀, p₀)) (𝓝 (θ t₀, p₀)) :=
    (ContinuousAt.comp (g := θ) (f := fun z : T × X.S => z.1) hθ continuousAt_fst).tendsto.prodMk_nhds
      continuousAt_snd
  have t4 : Tendsto (fun z : T × X.S => (z.1, F (θ z.1, z.2))) (𝓝 (t₀, p₀)) (𝓝 (t₀, F (θ t₀, p₀))) :=
    (continuousAt_fst (p := (t₀, p₀))).tendsto.prodMk_nhds (hF.tendsto.comp t3)
  have t5 : Tendsto (Prod.fst : T × X.S → T) (𝓝 (t₀, p₀)) (𝓝 t₀) := continuousAt_fst
  have hdm : ∀ᶠ z : T × X.S in 𝓝 (t₀, p₀), z.2 ∈ 𝒟.dom (c z.1) := by
    have k1 : ContinuousAt (fun y : T × X.S => (c y.1, y.2)) (t₀, p₀) :=
      (ContinuousAt.comp (g := c) (f := fun z : T × X.S => z.1) hct continuousAt_fst).prodMk continuousAt_snd
    exact k1.eventually (eventually_mem_dom hp hn)
  refine ⟨fun z => F' (z.1.2, F (z.1.1, z.2)), ?_, h2', ?_⟩
  · filter_upwards [t1.eventually h1, t2.eventually h1'] with z a1 a2
    have b1 : ContMDiffAt (𝓘(ℝ, W × W').prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
        (fun z : (W × W') × X.S => (z.1.1, z.2)) z :=
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
    have b2 : ContMDiffAt (𝓘(ℝ, W × W').prod 𝓘(ℝ, E2)) 𝓘(ℝ, W') ∞ (fun z : (W × W') × X.S => z.1.2) z :=
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffAt
    exact ContMDiffAt.comp (g := F') (f := fun z : (W × W') × X.S => (z.1.2, F (z.1.1, z.2))) z a2
      (b2.prodMk (ContMDiffAt.comp (g := F) (f := fun z : (W × W') × X.S => (z.1.1, z.2)) z a1 b1))
  · filter_upwards [h3, t4.eventually h3', t5.eventually hχ, hdm] with z a1 a2 a3 a4
    exact ⟨a2.1, (a3 _ a4 _ a1.1 _ a2.1 a1.2.symm a2.2.symm).symm⟩

/-- A family with the same values on the surfaces near `t₀`. -/
theorem SmoothLiftsAt.congr {θ : T → W} {c c₁ : T → PlumbingPar X} {c' c₁' : T → PlumbingPar Y}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {f₁ : ∀ t, 𝒟.Glued (c₁ t) → 𝒟'.Glued (c₁' t)} {t₀ : T}
    (h : SmoothLiftsAt 𝒟 𝒟' θ c c' f t₀) (hc : ∀ᶠ t in 𝓝 t₀, c₁ t = c t) (hc' : ∀ᶠ t in 𝓝 t₀, c₁' t = c' t)
    (hf : ∀ᶠ t in 𝓝 t₀, ∀ p p', f t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) p' →
      f₁ t (𝒟.proj (c₁ t) p) = 𝒟'.proj (c₁' t) p') : SmoothLiftsAt 𝒟 𝒟' θ c₁ c₁' f₁ t₀ := by
  intro p₀ hp hn
  rw [hc.self_of_nhds] at hp
  obtain ⟨F, h1, h2, h3⟩ := h p₀ hp hn
  have t5 : Tendsto (Prod.fst : T × X.S → T) (𝓝 (t₀, p₀)) (𝓝 t₀) := continuousAt_fst
  refine ⟨F, h1, h2, ?_⟩
  filter_upwards [h3, t5.eventually hc', t5.eventually hf] with z a1 a2 a3
  exact ⟨by rw [a2]; exact a1.1, (a3 _ _ a1.2.symm).symm⟩

end Lifts

/-! ## 2. Smooth families of isomorphisms -/

/-- The gluing parameters `a(t)` are, near `t₀`, a smooth function of `θ(t)`. -/
def SmoothGluingAt {m : ℕ} {X : NodalSurface m} (θ : T → W) (a : T → GluingPar X) (t₀ : T) : Prop :=
  ∃ C : W → (X.nodes → ℂ), (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ C w) ∧ ∀ᶠ t in 𝓝 t₀, (a t).1 = C (θ t)

namespace SmoothGluingAt

variable {m : ℕ} {X : NodalSurface m} {θ : T → W} {a : T → GluingPar X} {t₀ : T}

lemma smoothGluingPar (h : SmoothGluingAt θ a t₀) : SmoothGluingPar θ a t₀ := by
  obtain ⟨C, h1, h2⟩ := h; exact ⟨C, h1.self_of_nhds, h2⟩

lemma continuousAt (h : SmoothGluingAt θ a t₀) (hθ : ContinuousAt θ t₀) :
    ContinuousAt (fun t => (a t).toPlumbing) t₀ := h.smoothGluingPar.toPlumbing.continuousAt hθ

lemma comp_map {r : T' → T} {t₁ : T'} (h : SmoothGluingAt θ a (r t₁)) (hr : ContinuousAt r t₁) :
    SmoothGluingAt (fun t => θ (r t)) (fun t => a (r t)) t₁ := by
  obtain ⟨C, h1, h2⟩ := h; exact ⟨C, h1, hr.eventually h2⟩

lemma change {θ' : T → W'} {π : W' → W} (hπ : ContDiff ℝ ∞ π) (hθ : ∀ t, θ t = π (θ' t))
    (h : SmoothGluingAt θ a t₀) : SmoothGluingAt θ' a t₀ := by
  obtain rfl : θ = fun t => π (θ' t) := funext hθ
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨fun w => C (π w), (hπ.continuous.continuousAt.eventually h1).mono fun w hw => hw.comp w hπ.contDiffAt, h2⟩

end SmoothGluingAt

variable {m : ℕ} {X Y Z : NodalSurface m}

/-- **Smooth families of isomorphisms** `φ_t : S_{a(t)} → S'_{a'(t)}` with the inverses `ψ_t`, near `t₀`. -/
structure SmoothIsoAt (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y) (θ : T → W) (a : T → GluingPar X)
    (a' : T → GluingPar Y) (φ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟'.Glued (a' t).toPlumbing)
    (ψ : ∀ t, 𝒟'.Glued (a' t).toPlumbing → 𝒟.Glued (a t).toPlumbing) (t₀ : T) : Prop where
  par : SmoothGluingAt θ a t₀
  par' : SmoothGluingAt θ a' t₀
  /-- the lifts near the points which are not nodal -/
  lifts : SmoothLiftsAt 𝒟 𝒟' θ (fun t => (a t).toPlumbing) (fun t => (a' t).toPlumbing) φ t₀
  lifts' : SmoothLiftsAt 𝒟' 𝒟 θ (fun t => (a' t).toPlumbing) (fun t => (a t).toPlumbing) ψ t₀
  /-- the necks at the nodal points with parameter `0` -/
  nodes : ∀ x, (a t₀).toPlumbing.at' x = 0 → ∃ y,
    NeckFactorAt 𝒟 𝒟' θ (fun t => (a t).toPlumbing) (fun t => (a' t).toPlumbing) φ t₀ x y ∧
    NeckFactorAt 𝒟 𝒟' θ (fun t => (a t).toPlumbing) (fun t => (a' t).toPlumbing) φ t₀ (partner x) (partner y)
  nodes' : ∀ y, (a' t₀).toPlumbing.at' y = 0 → ∃ x,
    NeckFactorAt 𝒟' 𝒟 θ (fun t => (a' t).toPlumbing) (fun t => (a t).toPlumbing) ψ t₀ y x ∧
    NeckFactorAt 𝒟' 𝒟 θ (fun t => (a' t).toPlumbing) (fun t => (a t).toPlumbing) ψ t₀ (partner y) (partner x)

namespace SmoothIsoAt

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {𝒟'' : SmallDiskStructure Z} {θ : T → W}
  {a : T → GluingPar X} {a' : T → GluingPar Y} {φ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟'.Glued (a' t).toPlumbing}
  {ψ : ∀ t, 𝒟'.Glued (a' t).toPlumbing → 𝒟.Glued (a t).toPlumbing} {t₀ : T}

/-- The inverses. -/
lemma symm (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) : SmoothIsoAt 𝒟' 𝒟 θ a' a ψ φ t₀ :=
  ⟨h.par', h.par, h.lifts', h.lifts, h.nodes', h.nodes⟩

/-- After a map into the parameters. -/
theorem comp_map {r : T' → T} {t₁ : T'} (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ (r t₁)) (hr : ContinuousAt r t₁) :
    SmoothIsoAt 𝒟 𝒟' (fun t => θ (r t)) (fun t => a (r t)) (fun t => a' (r t)) (fun t => φ (r t))
      (fun t => ψ (r t)) t₁ where
  par := h.par.comp_map hr
  par' := h.par'.comp_map hr
  lifts := h.lifts.comp_map hr
  lifts' := h.lifts'.comp_map hr
  nodes x hx := let ⟨y, h1, h2⟩ := h.nodes x hx; ⟨y, h1.comp_map hr, h2.comp_map hr⟩
  nodes' x hx := let ⟨y, h1, h2⟩ := h.nodes' x hx; ⟨y, h1.comp_map hr, h2.comp_map hr⟩

/-- Change of the finitely many parameters. -/
theorem change {θ' : T → W'} {π : W' → W} (hπ : ContDiff ℝ ∞ π) (hθ : ∀ t, θ t = π (θ' t))
    (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) : SmoothIsoAt 𝒟 𝒟' θ' a a' φ ψ t₀ where
  par := h.par.change hπ hθ
  par' := h.par'.change hπ hθ
  lifts := h.lifts.change hπ hθ
  lifts' := h.lifts'.change hπ hθ
  nodes x hx := let ⟨y, h1, h2⟩ := h.nodes x hx; ⟨y, h1.change hπ hθ, h2.change hπ hθ⟩
  nodes' x hx := let ⟨y, h1, h2⟩ := h.nodes' x hx; ⟨y, h1.change hπ hθ, h2.change hπ hθ⟩

/-- **The composition** of `φ_t : S_{a(t)} → S'_{a'(t)}` and `φ'_t : S'_{a₂(t)} → S''_{a''(t)}`, `a₂(t) = a'(t)`. -/
theorem comp {θ' : T → W'} {a₂ : T → GluingPar Y} {a'' : T → GluingPar Z}
    {φ' : ∀ t, 𝒟'.Glued (a₂ t).toPlumbing → 𝒟''.Glued (a'' t).toPlumbing}
    {ψ' : ∀ t, 𝒟''.Glued (a'' t).toPlumbing → 𝒟'.Glued (a₂ t).toPlumbing}
    (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) (h' : SmoothIsoAt 𝒟' 𝒟'' θ' a₂ a'' φ' ψ' t₀)
    (hθ : ContinuousAt θ t₀) (hθ' : ContinuousAt θ' t₀) (ha : ∀ᶠ t in 𝓝 t₀, a₂ t = a' t)
    {χ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟''.Glued (a'' t).toPlumbing}
    {χi : ∀ t, 𝒟''.Glued (a'' t).toPlumbing → 𝒟.Glued (a t).toPlumbing}
    (hχ : ∀ᶠ t in 𝓝 t₀, ∀ p p' p'', φ t (𝒟.proj (a t).toPlumbing p) = 𝒟'.proj (a' t).toPlumbing p' →
      φ' t (𝒟'.proj (a₂ t).toPlumbing p') = 𝒟''.proj (a'' t).toPlumbing p'' →
        χ t (𝒟.proj (a t).toPlumbing p) = 𝒟''.proj (a'' t).toPlumbing p'')
    (hχi : ∀ᶠ t in 𝓝 t₀, ∀ p p' p'', ψ' t (𝒟''.proj (a'' t).toPlumbing p'') = 𝒟'.proj (a₂ t).toPlumbing p' →
      ψ t (𝒟'.proj (a' t).toPlumbing p') = 𝒟.proj (a t).toPlumbing p →
        χi t (𝒟''.proj (a'' t).toPlumbing p'') = 𝒟.proj (a t).toPlumbing p) :
    SmoothIsoAt 𝒟 𝒟'' (fun t => (θ t, θ' t)) a a'' χ χi t₀ := by
  have hc : ∀ᶠ t in 𝓝 t₀, (a₂ t).toPlumbing = (a' t).toPlumbing := ha.mono fun t h => by rw [h]
  have hc' : ∀ᶠ t in 𝓝 t₀, (a' t).toPlumbing = (a₂ t).toPlumbing := hc.mono fun t h => h.symm
  have hχ' : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ 𝒟.dom (a t).toPlumbing, ∀ p' ∈ 𝒟'.dom (a' t).toPlumbing,
      ∀ p'' ∈ 𝒟''.dom (a'' t).toPlumbing, φ t (𝒟.proj (a t).toPlumbing p) = 𝒟'.proj (a' t).toPlumbing p' →
      φ' t (𝒟'.proj (a₂ t).toPlumbing p') = 𝒟''.proj (a'' t).toPlumbing p'' →
        χ t (𝒟.proj (a t).toPlumbing p) = 𝒟''.proj (a'' t).toPlumbing p'' :=
    hχ.mono fun t h p _ p' _ p'' _ => h p p' p''
  have hχi' : ∀ᶠ t in 𝓝 t₀, ∀ p'' ∈ 𝒟''.dom (a'' t).toPlumbing, ∀ p' ∈ 𝒟'.dom (a₂ t).toPlumbing,
      ∀ p ∈ 𝒟.dom (a t).toPlumbing, ψ' t (𝒟''.proj (a'' t).toPlumbing p'') = 𝒟'.proj (a₂ t).toPlumbing p' →
      ψ t (𝒟'.proj (a' t).toPlumbing p') = 𝒟.proj (a t).toPlumbing p →
        χi t (𝒟''.proj (a'' t).toPlumbing p'') = 𝒟.proj (a t).toPlumbing p :=
    hχi.mono fun t h p'' _ p' _ p _ => h p p' p''
  have sw : ContDiff ℝ ∞ fun w : W × W' => (w.2, w.1) := contDiff_snd.prodMk contDiff_fst
  refine ⟨h.par.change (θ' := fun t => (θ t, θ' t)) contDiff_fst fun _ => rfl,
    h'.par'.change (θ' := fun t => (θ t, θ' t)) contDiff_snd fun _ => rfl,
    h.lifts.comp h'.lifts hθ hθ' hc hχ' (hct := h.par.continuousAt hθ),
    (h'.lifts'.comp h.lifts' hθ' hθ hc' hχi' (hct := h'.par'.continuousAt hθ')).change sw fun _ => rfl,
    fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, h1, h2⟩ := h.nodes x hx
    have hy : (a₂ t₀).toPlumbing.at' y = 0 := by rw [hc.self_of_nhds]; exact h1.at_eq'
    obtain ⟨z, h3, h4⟩ := h'.nodes y hy
    exact ⟨z, h1.comp h3 hθ hθ' hc hχ', h2.comp h4 hθ hθ' hc hχ'⟩
  · obtain ⟨y, h1, h2⟩ := h'.nodes' z hz
    have hy : (a' t₀).toPlumbing.at' y = 0 := by rw [hc'.self_of_nhds]; exact h1.at_eq'
    obtain ⟨x, h3, h4⟩ := h.nodes' y hy
    exact ⟨x, (h1.comp h3 hθ' hθ hc' hχi').change sw fun _ => rfl, (h2.comp h4 hθ' hθ hc' hχi').change sw fun _ => rfl⟩

/-- **The maps `φ_t` in the necks, in polar coordinates** (Appendix 5.1), at a nodal point `x` with `a_x(t₀) = 0`: they
are `(s, t) ↦ Ψ(θ, (s, t))` for `s > S₀` (and `s < R/2 + Δ` on glued necks), and `Ψ` satisfies the hypotheses of
Theorem 5.1. -/
theorem exists_polar [FiniteDimensional ℝ W] (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) (hθ : ContinuousAt θ t₀) {x}
    (hx : (a t₀).toPlumbing.at' x = 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) : ∃ y, (a' t₀).toPlumbing.at' y = 0 ∧
      φ t₀ (𝒟.proj (a t₀).toPlumbing x.1) = 𝒟'.proj (a' t₀).toPlumbing y.1 ∧
      φ t₀ (𝒟.proj (a t₀).toPlumbing (partner x).1) = 𝒟'.proj (a' t₀).toPlumbing (partner y).1 ∧
      ∃ (O : Set W) (Ψ : W × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (S₀ : ℝ), 0 < S₀ ∧ θ t₀ ∈ O ∧ Comp51.c51_MapHyp O Ψ ∧
        ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, S₀ < p.1 →
          ((a t).toPlumbing.at' x ≠ 0 → p.1 < Neck.glLength ((a t).1 (nodeOf x)) / 2 + Δ) →
          0 < (Ψ (θ t, p)).1 ∧
          ((a' t).toPlumbing.at' y ≠ 0 → (Ψ (θ t, p)).1 ≤ Neck.glLength ((a' t).1 (nodeOf y)) / 2 + M) ∧
          𝒟'.pos y (Ψ (θ t, p)) ∈ 𝒟'.dom (a' t).toPlumbing ∧
          𝒟'.proj (a' t).toPlumbing (𝒟'.pos y (Ψ (θ t, p))) = φ t (𝒟.proj (a t).toPlumbing (𝒟.pos x p)) := by
  obtain ⟨y, h1, h2⟩ := h.nodes x hx
  obtain ⟨C, hC, hCe⟩ := h.par
  have e1 : ∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ (fun w => C w (nodeOf x)) w := hC.mono fun w h => contDiffAt_pi.1 h _
  have e2 : ∀ᶠ t in 𝓝 t₀, (a t).toPlumbing.at' x = gluingConst (C (θ t) (nodeOf x)) :=
    hCe.mono fun t h => by rw [GluingPar.toPlumbing_at, GluingPar.at', h]
  have e3 : ∀ᶠ t in 𝓝 t₀, (a' t).toPlumbing.at' y = gluingConst ((a' t).1 (nodeOf y)) := 
    Eventually.of_forall fun t => GluingPar.toPlumbing_at _ y
  have H := h1.exists_polar hθ e1 e2 e3 hΔ
  obtain ⟨O, Ψ, M, S₀, k1, k2, k3, k4⟩ := H
  refine ⟨y, h1.at_eq', h1.node, h2.node, O, Ψ, M, S₀, k1, k2, k3, ?_⟩
  filter_upwards [k4, hCe] with t a1 a2 p hs hs'
  have e : Neck.glLength (C (θ t) (nodeOf x)) = Neck.glLength ((a t).1 (nodeOf x)) :=
    by rw [a2]
  exact (a1 p hs (by rw [e]; exact hs')).2

end SmoothIsoAt

/-- **The same family**, given by other expressions near `t₀`. -/
theorem SmoothIsoAt.congr {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {θ : T → W}
    {a a₁ : T → GluingPar X} {a' a₁' : T → GluingPar Y} {φ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟'.Glued (a' t).toPlumbing}
    {ψ : ∀ t, 𝒟'.Glued (a' t).toPlumbing → 𝒟.Glued (a t).toPlumbing}
    {φ₁ : ∀ t, 𝒟.Glued (a₁ t).toPlumbing → 𝒟'.Glued (a₁' t).toPlumbing}
    {ψ₁ : ∀ t, 𝒟'.Glued (a₁' t).toPlumbing → 𝒟.Glued (a₁ t).toPlumbing} {t₀ : T}
    (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) (ha : ∀ᶠ t in 𝓝 t₀, a₁ t = a t) (ha' : ∀ᶠ t in 𝓝 t₀, a₁' t = a' t)
    (hφ : ∀ᶠ t in 𝓝 t₀, ∀ p p', φ t (𝒟.proj (a t).toPlumbing p) = 𝒟'.proj (a' t).toPlumbing p' →
      φ₁ t (𝒟.proj (a₁ t).toPlumbing p) = 𝒟'.proj (a₁' t).toPlumbing p')
    (hψ : ∀ᶠ t in 𝓝 t₀, ∀ p' p, ψ t (𝒟'.proj (a' t).toPlumbing p') = 𝒟.proj (a t).toPlumbing p →
      ψ₁ t (𝒟'.proj (a₁' t).toPlumbing p') = 𝒟.proj (a₁ t).toPlumbing p) : SmoothIsoAt 𝒟 𝒟' θ a₁ a₁' φ₁ ψ₁ t₀ := by
  have hc : ∀ᶠ t in 𝓝 t₀, (a₁ t).toPlumbing = (a t).toPlumbing := ha.mono fun t h => by rw [h]
  have hc' : ∀ᶠ t in 𝓝 t₀, (a₁' t).toPlumbing = (a' t).toPlumbing := ha'.mono fun t h => by rw [h]
  have hφ' : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ 𝒟.dom (a t).toPlumbing, ∀ p' ∈ 𝒟'.dom (a' t).toPlumbing,
      φ t (𝒟.proj (a t).toPlumbing p) = 𝒟'.proj (a' t).toPlumbing p' →
      φ₁ t (𝒟.proj (a₁ t).toPlumbing p) = 𝒟'.proj (a₁' t).toPlumbing p' := hφ.mono fun t h p _ p' _ => h p p'
  have hψ' : ∀ᶠ t in 𝓝 t₀, ∀ p' ∈ 𝒟'.dom (a' t).toPlumbing, ∀ p ∈ 𝒟.dom (a t).toPlumbing,
      ψ t (𝒟'.proj (a' t).toPlumbing p') = 𝒟.proj (a t).toPlumbing p →
      ψ₁ t (𝒟'.proj (a₁' t).toPlumbing p') = 𝒟.proj (a₁ t).toPlumbing p := hψ.mono fun t h p' _ p _ => h p' p
  refine ⟨?_, ?_, h.lifts.congr hc hc' hφ, h.lifts'.congr hc' hc hψ, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨C, h1, h2⟩ := h.par
    exact ⟨C, h1, by filter_upwards [h2, ha] with t b1 b2; rw [b2, b1]⟩
  · obtain ⟨C, h1, h2⟩ := h.par'
    exact ⟨C, h1, by filter_upwards [h2, ha'] with t b1 b2; rw [b2, b1]⟩
  · rw [hc.self_of_nhds] at hx
    obtain ⟨y, h1, h2⟩ := h.nodes x hx
    exact ⟨y, h1.congr hc hc' hφ', h2.congr hc hc' hφ'⟩
  · rw [hc'.self_of_nhds] at hy
    obtain ⟨x, h1, h2⟩ := h.nodes' y hy
    exact ⟨x, h1.congr hc' hc hψ', h2.congr hc' hc hψ'⟩

/-! ## 3. Core-smooth families over a finite-dimensional space -/

section Family

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} [FiniteDimensional ℝ W]
  {c : W → PlumbingPar X} {c' : W → PlumbingPar Y} {f : ∀ w, 𝒟.Glued (c w) → 𝒟'.Glued (c' w)}
  {g : ∀ w, 𝒟'.Glued (c' w) → 𝒟.Glued (c w)} {w₀ : W}

/-- **The inverse family is core-smooth**, for a core-smooth family of isomorphisms. -/
theorem coreSmoothAt_symm (hf : CoreSmoothAt 𝒟 𝒟' id c c' f w₀) (hc : ContinuousAt c w₀) (hc' : SmoothPar id c' w₀)
    (hiso : ∃ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) (k' : AlmostComplexStructure E2 Y.S)
      (hk' : 𝒟'.AgreesOn k') (φ : (𝒟.glueC (c w₀) k hk).Iso (𝒟'.glueC (c' w₀) k' hk')), ∀ ζ, φ.φ ζ = f w₀ ζ)
    (hg : ∀ᶠ w in 𝓝 w₀, ∀ ζ, g w (f w ζ) = ζ) : CoreSmoothAt 𝒟' 𝒟 id c' c g w₀ := by
  obtain ⟨k, hk, k', hk', φ, hφ⟩ := hiso
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
  refine hf.inv continuousAt_id hc hc' φ.φ (fun ζ => (hφ ζ).symm) (fun p hp hpn => ?_) hg
  have h0 : (c w₀).at' ⟨p, hpn⟩ = 0 := (nodal_mem_dom_iff ⟨p, hpn⟩).1 hp
  have h1 : s(𝒟.proj (c w₀) p, 𝒟.proj (c w₀) (partner ⟨p, hpn⟩).1) ∈ (𝒟.glueC (c w₀) k hk).nodes := ⟨⟨p, hpn⟩, h0, rfl⟩
  obtain ⟨y, hy, h2⟩ : s(φ.φ (𝒟.proj (c w₀) p), φ.φ (𝒟.proj (c w₀) (partner ⟨p, hpn⟩).1)) ∈
    𝒟'.gluedNodes (c' w₀) := iso_mem_nodes φ h1
  rw [← hφ]
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨y.1, (nodal_mem_dom_iff y).2 hy, y.2, h3.symm⟩
  · exact ⟨(partner y).1, (nodal_mem_dom_iff _).2 (by rwa [(c' w₀).at_partner]), (partner y).2, h3.symm⟩

/-- **A family over a neighbourhood of `w₀` which is core-smooth at every parameter**, together with its inverses, has
smooth lifts and the normal form in the necks. -/
theorem smoothIsoAt_of_core {a : W → GluingPar X} {a' : W → GluingPar Y}
    {f : ∀ w, 𝒟.Glued (a w).toPlumbing → 𝒟'.Glued (a' w).toPlumbing}
    {g : ∀ w, 𝒟'.Glued (a' w).toPlumbing → 𝒟.Glued (a w).toPlumbing} (ha : SmoothGluingAt id a w₀)
    (ha' : SmoothGluingAt id a' w₀)
    (hf : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id (fun w => (a w).toPlumbing) (fun w => (a' w).toPlumbing) f w)
    (hiso : ∀ᶠ w in 𝓝 w₀, ∃ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) (k' : AlmostComplexStructure E2 Y.S)
      (hk' : 𝒟'.AgreesOn k') (φ : (𝒟.glueC (a w).toPlumbing k hk).Iso (𝒟'.glueC (a' w).toPlumbing k' hk')),
        ∀ ζ, φ.φ ζ = f w ζ)
    (hg : ∀ᶠ w in 𝓝 w₀, ∀ ζ, g w (f w ζ) = ζ) : SmoothIsoAt 𝒟 𝒟' id a a' f g w₀ := by
  have hp : ∀ {X : NodalSurface m} {a : W → GluingPar X}, SmoothGluingAt id a w₀ →
      ∀ᶠ w in 𝓝 w₀, SmoothPar id (fun w => (a w).toPlumbing) w := by
    rintro X a ⟨C, h1, h2⟩
    filter_upwards [h1, h2.eventually_nhds] with w b1 b2
    exact SmoothGluingPar.toPlumbing ⟨C, b1, b2⟩
  have hs := hp ha
  have hs' := hp ha'
  have hgs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟' 𝒟 id (fun w => (a' w).toPlumbing) (fun w => (a w).toPlumbing) g w := by
    filter_upwards [hf, hs, hs', hiso, hg.eventually_nhds] with w b1 b2 b3 b4 b5
    exact coreSmoothAt_symm b1 (b2.continuousAt continuousAt_id) b3 b4 b5
  have hc := hs.self_of_nhds.continuousAt continuousAt_id
  have hc' := hs'.self_of_nhds.continuousAt continuousAt_id
  have H : IsoFamilyAt 𝒟 𝒟' (fun w => (a w).toPlumbing) (fun w => (a' w).toPlumbing) f g w₀ :=
    ⟨hc, hc', hf.self_of_nhds.coreContinuousAt continuousAt_id, hgs.self_of_nhds.coreContinuousAt continuousAt_id,
      hiso, hg⟩
  exact ⟨ha, ha', CoreSmoothAt.smoothLiftsAt hf hc hs', CoreSmoothAt.smoothLiftsAt hgs hc' hs,
    fun x hx => H.exists_neckFactorAt (hf.and hs') hx, fun y hy => H.symm.exists_neckFactorAt (hgs.and hs) hy⟩

end Family

end GWMemoir.General
