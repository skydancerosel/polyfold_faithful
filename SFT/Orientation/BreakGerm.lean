import SFT.Orientation.VariationsGerm

/-!
# A germ of isomorphisms between two families, read on the fixed surfaces, with moving points

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Theorems 2.13 and 2.19); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3.

Let `φ_o : α_o → α'_{μ(o)}` be the germ of isomorphisms which takes the points `y_i(w)` to the marked points `i` of `α'`. In `germMap` the points `y_i` are fixed. Here they move: the parameters are `(O(w), y(w))`, with `w` in a finite-dimensional space.

* `movedMap`: the maps `(α_{o₀}, j*(ν(w))) → (α'_{o₀'}, j*(ν'(w)))` between the fixed surfaces; `movedBack`: their inverses.
* **`movedMap_spec`**: they are isomorphisms, equal to `χ` at `w = 0`, and take the point `y_i(w)` to the point `i`.
* **`movedBack_smooth`**: the inverses are smooth in both variables off the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily

noncomputable section

namespace SFT.Orientation

variable {L : Type} {α : MarkedSurface L} {α' : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O} {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}
  (g : PtGerm χ y) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The parameters: the surface `O(w)` with the points `y(w)`. -/
abbrev movT (O : W → F.O) (q : W → α'.marks → α.X.S) (w : W) : DomainPar F.𝒟 α'.marks := ptPar F (O w) (q w)

/-- The maps `(α_{o₀}, j*(ν(w))) → (α'_{o₀'}, j*(ν'(w)))` given by the germ, for the parameters `(O(w), y(w))`. -/
def movedMap (O : W → F.O) (q : W → α'.marks → α.X.S) (w : W) (ζ : F.𝒟.Glued (F.c .exponential o₀)) : F'.𝒟.Glued (F'.c .exponential o₀') :=
  invFam (fun w => frM o₀' (g.μ (movT O q w))) w (g.φ (movT O q w) (frM o₀ (O w) ζ))

/-- The inverse maps. -/
def movedBack (O : W → F.O) (q : W → α'.marks → α.X.S) (w : W) : F'.𝒟.Glued (F'.c .exponential o₀') → F.𝒟.Glued (F.c .exponential o₀) :=
  invFam (movedMap g O q) w

variable {O : W → F.O} {q : W → α'.marks → α.X.S} {ν : W → F.Npar o₀ × F.𝔡.E} {ν' : W → F'.Npar o₀' × F'.𝔡.E}
  (h : NeckAlong o₀ O ν) (hq : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => q w i) 0) (hq0 : q 0 = y) (h' : NeckAlong o₀' (fun w => g.μ (movT O q w)) ν')

omit [FiniteDimensional ℝ W] in
include h hq in
theorem smoothInto_movT : SmoothInto (movT O q) 0 := by
  refine smoothInto_ptPar F ?_ hq
  exact (ContDiffAt.comp (0 : W) (g := neckPar o₀) (by rw [h.zero]; exact contDiffAt_neckPar o₀) h.smooth).congr_of_eventuallyEq h.eq

omit [FiniteDimensional ℝ W] in
include h hq0 in
theorem movT_zero : movT O q 0 = ptPar F o₀ y := by
  change ptPar F (O 0) (q 0) = _
  rw [h.base, hq0]

omit [FiniteDimensional ℝ W] in
include h hq hq0 in
theorem tendsto_movT : Tendsto (movT O q) (𝓝 0) (𝓝 (ptPar F o₀ y)) := by
  have := (smoothInto_movT h hq).continuousAt
  rwa [ContinuousAt, movT_zero h hq0] at this

omit [FiniteDimensional ℝ W] in
include h' in
theorem eventually_invFr : ∀ᶠ w in 𝓝 (0 : W), ∀ ζ, invFam (fun w => frM o₀' (g.μ (movT O q w))) w (frM o₀' (g.μ (movT O q w)) ζ) = ζ := by
  filter_upwards [h'.exists_iso] with w ⟨⟨Φ, hΦ⟩, _⟩
  exact leftInverse_invFun (f := frM o₀' (g.μ (movT O q w))) fun a b hab => Φ.φ.injective ((hΦ a).trans (hab.trans (hΦ b).symm))

omit [FiniteDimensional ℝ W] in
include h hq hq0 h' in
/-- **The maps `movedMap`** are isomorphisms `(α_{o₀}, j*(ν(w))) → (α'_{o₀'}, j*(ν'(w)))`, equal to `χ` at `w = 0`; they take the point `y_i(w)` to the marked point `i`. After the passage to the glued surfaces they are the maps of the germ. -/
theorem movedMap_spec [Finite α'.marks] (hy : IsStartPt χ y) (hyd : ∀ i x, y i ∉ F.𝒟.cdisk x 1) :
    (∀ᶠ w in 𝓝 (0 : W), (∃ Φ : (withJ (F.surf .exponential o₀).X (neckJ o₀ (ν w))).Iso (withJ (F'.surf .exponential o₀').X (neckJ o₀' (ν' w))), ∀ p, Φ.φ p = movedMap g O q w p) ∧
      ∀ p, frM o₀' (g.μ (movT O q w)) (movedMap g O q w p) = g.φ (movT O q w) (frM o₀ (O w) p)) ∧
    (∀ p, movedMap g O q 0 p = χ.φ p) ∧
    ∀ᶠ w in 𝓝 (0 : W), ∀ i, movedMap g O q w (F.𝒟.proj (F.c .exponential o₀) (q w i)) = F'.𝒟.proj (F'.c .exponential o₀') i := by
  have hT0 := tendsto_movT h hq hq0
  have ev := hT0.eventually g.smooth
  have hinv := eventually_invFr g h'
  have hiso : ∀ᶠ w in 𝓝 (0 : W), (∃ Φ : (withJ (F.surf .exponential o₀).X (neckJ o₀ (ν w))).Iso (withJ (F'.surf .exponential o₀').X (neckJ o₀' (ν' w))), ∀ p, Φ.φ p = movedMap g O q w p) ∧
      ∀ p, frM o₀' (g.μ (movT O q w)) (movedMap g O q w p) = g.φ (movT O q w) (frM o₀ (O w) p) := by
    filter_upwards [h.exists_iso, ev, h'.exists_iso, hinv] with w ⟨⟨Φ₁, h1⟩, _⟩ h2 ⟨⟨Φ₃, h3⟩, _⟩ h4
    obtain ⟨Φ₂, h2⟩ := h2.iso
    let Φ₂' : (F.surf .exponential (O w)).X.Iso (F'.surf .exponential (g.μ (movT O q w))).X := Φ₂.1
    have e1 : ∀ p, Φ₂'.φ (Φ₁.φ p) = g.φ (movT O q w) (frM o₀ (O w) p) := fun p => (h2 _).trans (congrArg _ (h1 p))
    have e2 : ∀ ζ, Φ₃.φ.symm ζ = invFam (fun w => frM o₀' (g.μ (movT O q w))) w ζ := fun ζ => (h4 _).symm.trans (congrArg _ ((h3 _).symm.trans (Φ₃.φ.apply_symm_apply ζ)))
    have e3 : ∀ p, Φ₃.φ.symm (Φ₂'.φ (Φ₁.φ p)) = movedMap g O q w p := fun p => (congrArg Φ₃.φ.symm (e1 p)).trans (e2 _)
    refine ⟨⟨(Φ₁.trans Φ₂').trans Φ₃.symm, e3⟩, fun p => ?_⟩
    rw [← e3 p, ← h3]
    exact (Φ₃.φ.apply_symm_apply _).trans (e1 p)
  refine ⟨hiso, fun p => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential o₀)) p
    obtain ⟨q', hq', hpq⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c .exponential o₀')) (χ.φ (F.𝒟.proj (F.c .exponential o₀) p))
    have key : ∀ o : F.O, o = o₀ → g.φ (ptPar F o y) (F.𝒟.proj (F.c .exponential o) p) = F'.𝒟.proj (F'.c .exponential (g.μ (ptPar F o y))) q' := by
      rintro _ rfl; exact g.start_φ _ q' hq' hpq.symm
    have key' : ∀ z, z = y → g.φ (ptPar F (O 0) z) (F.𝒟.proj (F.c .exponential (O 0)) p) = F'.𝒟.proj (F'.c .exponential (g.μ (ptPar F (O 0) z))) q' := by
      rintro _ rfl; exact key _ h.base
    have e1 : g.φ (movT O q 0) (frM o₀ (O 0) (F.𝒟.proj (F.c .exponential o₀) p)) = frM o₀' (g.μ (movT O q 0)) (F'.𝒟.proj (F'.c .exponential o₀') q') :=
      ((congrArg _ (h.apply_zero hp)).trans (key' _ hq0)).trans (h'.apply_zero hq').symm
    exact (congrArg _ e1).trans ((hinv.self_of_nhds _).trans hpq)
  · have hoff : ∀ᶠ w in 𝓝 (0 : W), ∀ i x, q w i ∉ F.𝒟.cdisk x 1 := by
      have := (finite_nodalPts α.X).to_subtype
      refine eventually_all.2 fun i => eventually_all.2 fun x => ?_
      have h1 : ContinuousAt (fun w => q w i) 0 := (hq i).continuousAt
      exact h1.eventually ((F.𝒟.isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds (by change q 0 i ∉ _; rw [hq0]; exact hyd i x))
    filter_upwards [h.exists_iso, hT0.eventually (g.apply_point hy), h'.exists_iso, hinv, hoff] with w ⟨_, h1⟩ h2 ⟨_, h3⟩ h4 h5 i
    have hid : ∀ x, i.1 ∉ F'.𝒟.cdisk x 1 := fun x hx => disjoint_left.1 F'.off_marks (mem_union.2 ⟨x, hx⟩) i.2
    have e1 : g.φ (movT O q w) (frM o₀ (O w) (F.𝒟.proj (F.c .exponential o₀) (q w i))) = frM o₀' (g.μ (movT O q w)) (F'.𝒟.proj (F'.c .exponential o₀') i) := by
      rw [h1 _ (h5 i), h3 _ hid]; exact h2 i
    exact (congrArg _ e1).trans (h4 _)

include h hq hq0 h' in
/-- The maps `movedMap` are smooth in both variables, read on the parts of the glued surfaces. -/
theorem coreSmoothAt_movedMap : CoreSmoothAt F.𝒟 F'.𝒟 id (fun _ : W => F.c .exponential o₀) (fun _ => F'.c .exponential o₀') (movedMap g O q) 0 := by
  have ev := (tendsto_movT h hq hq0).eventually g.smooth
  have hs := smoothInto_movT h hq
  have s1 := h.coreSmoothAt
  have s2 := (ev.self_of_nhds.smooth _ (movT O q) 0 rfl hs).2
  have s3 := h'.coreSmoothAt
  have hpar : SmoothPar id (fun w => F'.c .exponential (g.μ (movT O q w))) 0 := by
    refine SmoothGluingPar.par (κ := .exponential) (a := fun w => F'.a (g.μ (movT O q w))) ?_
    exact ⟨fun w => (g.μ (movT O q w)).1.1, contDiffAt_fst.comp _ (ev.self_of_nhds.smooth _ (movT O q) 0 rfl hs).1, Eventually.of_forall fun _ => rfl⟩
  have s4 := coreSmoothAt_symm s3 continuousAt_const hpar (by
    obtain ⟨⟨Φ, hΦ⟩, _⟩ := h'.exists_iso.self_of_nhds
    have e : neckJ o₀' (ν' 0) = (F'.surf .exponential o₀').X.j := by rw [h'.zero, neckJ_zero]
    refine ⟨_, F'.agreesOn o₀', _, F'.agreesOn _, { φ := Φ.φ, holo := ?_, nodes := Φ.nodes, marked := Φ.marked }, hΦ⟩
    have key : ∀ k, k = neckJ o₀' (ν' 0) → IsHolDiffeo (Φ.φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F'.surf .exponential o₀').X.S (F'.surf .exponential (g.μ (movT O q 0))).X.S ∞) k (F'.surf .exponential (g.μ (movT O q 0))).X.j := by
      rintro _ rfl; exact Φ.holo
    exact key _ e.symm) (eventually_invFr g h')
  exact s4.comp' (s2.comp' s1 continuousAt_id) continuousAt_id

include h hq hq0 h' in
/-- **The inverse maps `movedBack`** are smooth in both variables at `w = 0`, off the nodal points; near `w = 0` they are the inverses of `movedMap`. -/
theorem movedBack_spec [Finite α'.marks] (hy : IsStartPt χ y) (hyd : ∀ i x, y i ∉ F.𝒟.cdisk x 1) :
    (∀ᶠ w in 𝓝 (0 : W), (∀ p, movedBack g O q w (movedMap g O q w p) = p) ∧ ∀ p, movedMap g O q w (movedBack g O q w p) = p) ∧
    ∀ p ∉ nodalPts (F'.surf .exponential o₀').X, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × (F'.surf .exponential o₀').X.S => movedBack g O q z.1 z.2) (0, p) := by
  obtain ⟨k1, k2, -⟩ := movedMap_spec g h hq hq0 h' hy hyd
  have hinv : ∀ᶠ w in 𝓝 (0 : W), (∀ p, movedBack g O q w (movedMap g O q w p) = p) ∧ ∀ p, movedMap g O q w (movedBack g O q w p) = p := by
    filter_upwards [k1] with w ⟨⟨Φ, hΦ⟩, _⟩
    have a1 : ∀ p, movedBack g O q w (movedMap g O q w p) = p := leftInverse_invFun (f := movedMap g O q w) fun a b hab => Φ.φ.injective ((hΦ a).trans (hab.trans (hΦ b).symm))
    refine ⟨a1, fun p => ?_⟩
    obtain ⟨p', hp'⟩ := Φ.φ.surjective p
    have e : movedMap g O q w p' = p := (hΦ p').symm.trans hp'
    exact e ▸ congrArg (movedMap g O q w) (a1 p')
  refine ⟨hinv, fun p hp => ?_⟩
  have s6 := coreSmoothAt_symm (coreSmoothAt_movedMap g h hq hq0 h') continuousAt_const ⟨fun _ => (F'.c .exponential o₀').1, contDiffAt_const, Eventually.of_forall fun _ => rfl⟩
    ⟨_, F.agreesOn o₀, _, F'.agreesOn o₀', { φ := χ.φ, holo := χ.holo, nodes := χ.nodes, marked := χ.marked }, fun ζ => (k2 ζ).symm⟩ (hinv.mono fun w hw => hw.1)
  obtain ⟨p, hpd, rfl⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c .exponential o₀')) p
  exact contMDiffAt_of_coreSmoothAt_const (T := W) (θ := id) s6 (g := movedBack g O q) (fun s hs => by simpa using hs) (fun _ _ => rfl) hpd fun hn => hp (nodal_proj hpd hn)

end SFT.Orientation
