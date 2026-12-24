import GWMemoir.General.TransitionDomain
import GWMemoir.General.TransitionSmoothIso
import GWMemoir.General.LiftedFormNeckReadings

/-!
# The isomorphisms of a transition germ and their inverses near the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and Appendix 5.1.
Let `T` be the data of Lemmas 3.14–3.16 for an isomorphism `Φ₀ : α_{q₀} → α'_{q₀'}`: finitely many coordinates `θ(q)` and
isomorphisms `f_w : S_{a(w)} → S'_{a'(w)}`, `w ∈ W`.

* `DomainTransition.exists_inverse`: the inverses `g_w`;
* **`DomainTransition.smoothIsoAt`**: at every `w ∈ W` the maps `f_w` and `g_w` have lifts which are smooth in a
  neighbourhood, and are smooth families in the coordinates of the necks;
* `DomainTransition.smoothIsoAt_θ`: the same for the families `q ↦ f_{θ(q)}`, `q ↦ g_{θ(q)}`;
* **`DomainTransition.exists_neck_polar`**: the inverses `g_{θ(q)}` in polar coordinates near the nodal points `x'` with
  `a'_{x'} = 0`, in the form of Theorem 5.1.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

namespace DomainTransition

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {hT' : SmallDiskStructure.TorusConstituents α'.dom}
  {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
  {Φ₀ : StableMap.Iso (GoodData.fam hT q₀) (GoodData.fam hT' q₀')} (T : DomainTransition hT hT' Φ₀)

/-- The gluing parameter `a(w)`. -/
abbrev src (w : T.B) : GluingPar (stabSurface α D.stabSet).X := (T.τ w).1

/-- The gluing parameter `a'(w)`. -/
abbrev tgt (w : T.B) : GluingPar (stabSurface α' D'.stabSet).X := D'.family.a (T.μ w)

/-- The maps `g_w`, `w ∈ W`, are the inverses of the isomorphisms `f_w`. -/
def IsInverse (g : ∀ w, D'.family.𝒟.Glued (T.tgt w).toPlumbing → D.family.𝒟.Glued (T.src w).toPlumbing) : Prop :=
  ∀ w ∈ T.W, (∀ ζ, g w (T.f w ζ) = ζ) ∧ ∀ ζ, T.f w (g w ζ) = ζ

/-- **The inverses exist.** -/
theorem exists_inverse : ∃ g, T.IsInverse g := by
  classical
  have h : ∀ w, ∃ g : D'.family.𝒟.Glued (T.tgt w).toPlumbing → D.family.𝒟.Glued (T.src w).toPlumbing,
      w ∈ T.W → (∀ ζ, g (T.f w ζ) = ζ) ∧ ∀ ζ, T.f w (g ζ) = ζ := fun w => by
    by_cases hw : w ∈ T.W
    · obtain ⟨φ, hφ⟩ := T.iso w hw
      exact ⟨φ.symm.φ, fun _ => ⟨fun ζ => by rw [← hφ]; exact φ.symm_apply_apply ζ,
        fun ζ => by rw [← hφ]; exact φ.apply_symm_apply ζ⟩⟩
    · exact ⟨fun _ => D.family.𝒟.proj _ (dom_nonempty (𝒟 := D.family.𝒟) (c := (T.src w).toPlumbing)).some,
        fun h => absurd h hw⟩
  choose g hg using h
  exact ⟨g, hg⟩

lemma smoothGluingAt_src {w : T.B} (hw : w ∈ T.W) : SmoothGluingAt id T.src w :=
  ⟨T.aL, Eventually.of_forall fun _ => T.aL.contDiff.contDiffAt,
    Filter.eventually_of_mem (T.isOpen_W.mem_nhds hw) fun _ h => T.gl_τ _ h⟩

lemma smoothGluingAt_tgt {w : T.B} (hw : w ∈ T.W) : SmoothGluingAt id T.tgt w :=
  ⟨fun w => (T.μ w).1.1, Filter.eventually_of_mem (T.isOpen_W.mem_nhds hw) fun w' h =>
    contDiff_fst.contDiffAt.comp w' (T.smooth_μ w' h), Eventually.of_forall fun _ => rfl⟩

/-- **The isomorphisms `f_w` and their inverses** have smooth lifts, and are smooth families in the coordinates of the
necks, at every `w ∈ W`. -/
theorem smoothIsoAt {g} (hg : T.IsInverse g) {w : T.B} (hw : w ∈ T.W) :
    SmoothIsoAt D.family.𝒟 D'.family.𝒟 id T.src T.tgt T.f g w := by
  have hW := T.isOpen_W.mem_nhds hw
  refine smoothIsoAt_of_core (T.smoothGluingAt_src hw) (T.smoothGluingAt_tgt hw)
    (Filter.eventually_of_mem hW fun w' h => T.core w' h) (Filter.eventually_of_mem hW fun w' h => ?_)
    (Filter.eventually_of_mem hW fun w' h => (hg w' h).1)
  obtain ⟨φ, hφ⟩ := T.iso w' h
  exact ⟨_, _, _, D'.family.agreesOn (T.μ w'), φ, hφ⟩

lemma continuousAt_θ {p : D.ParSp 0} (hp : p ∈ T.N) : ContinuousAt T.θ p :=
  (continuousOn_of_isScSmooth T.smooth_θ).continuousAt (T.isOpen_N.mem_nhds hp)

/-- The same for the families `q ↦ f_{θ(q)}`, `q ↦ g_{θ(q)}`, at every `q` near `q₀`. -/
theorem smoothIsoAt_θ {g} (hg : T.IsInverse g) {p : D.ParSp 0} (hp : p ∈ T.N) :
    SmoothIsoAt D.family.𝒟 D'.family.𝒟 T.θ (fun p => T.src (T.θ p)) (fun p => T.tgt (T.θ p)) (fun p => T.f (T.θ p))
      (fun p => g (T.θ p)) p :=
  (T.smoothIsoAt hg (T.mapsTo_θ hp)).comp_map (T.continuousAt_θ hp)

/-- **The inverses in the necks, in polar coordinates** (Appendix 5.1).  Let `x'` be a nodal point with
`a'_{x'}(θ(p₀)) = 0`.  Then `g_{θ(p₀)}` maps `x'` and its partner to a nodal point `x` with `a_x(θ(p₀)) = 0` and its
partner, and near `p₀` the maps `g_{θ(p)}` are `(s, t) ↦ Ψ(θ(p), (s, t))` for `s > S₀` (and `s < R'/2 + 2` on glued necks),
where `Ψ` satisfies the hypotheses of Theorem 5.1. -/
theorem exists_neck_polar {g} (hg : T.IsInverse g) {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ T.N) (x' : nodalPts α'.dom)
    (h0 : (T.tgt (T.θ p₀)).toPlumbing.at' x' = 0) :
    ∃ x : nodalPts α.dom, (T.src (T.θ p₀)).toPlumbing.at' x = 0 ∧
      g (T.θ p₀) (D'.family.𝒟.proj (T.tgt (T.θ p₀)).toPlumbing x'.1) =
        D.family.𝒟.proj (T.src (T.θ p₀)).toPlumbing x.1 ∧
      g (T.θ p₀) (D'.family.𝒟.proj (T.tgt (T.θ p₀)).toPlumbing (partner x').1) =
        D.family.𝒟.proj (T.src (T.θ p₀)).toPlumbing (partner x).1 ∧
      ∃ (O : Set T.B) (Ψ : T.B × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (S₀ : ℝ), 0 < S₀ ∧ T.θ p₀ ∈ O ∧ Comp51.c51_MapHyp O Ψ ∧
        ∀ᶠ p in 𝓝 p₀, ∀ st : ℝ × ℝ, S₀ < st.1 →
          ((T.tgt (T.θ p)).toPlumbing.at' x' ≠ 0 → st.1 < HolAtlas.lenAt (T.tgt (T.θ p)).1 x' / 2 + 2) →
          0 < (Ψ (T.θ p, st)).1 ∧
          ((T.src (T.θ p)).toPlumbing.at' x ≠ 0 →
            (Ψ (T.θ p, st)).1 ≤ HolAtlas.lenAt (T.src (T.θ p)).1 x / 2 + M) ∧
          D.A.neckPt x (Ψ (T.θ p, st)) ∈ D.family.𝒟.dom (T.src (T.θ p)).toPlumbing ∧
          D.family.𝒟.proj (T.src (T.θ p)).toPlumbing (D.A.neckPt x (Ψ (T.θ p, st))) =
            g (T.θ p) (D'.family.𝒟.proj (T.tgt (T.θ p)).toPlumbing (D'.A.neckPt x' st)) := by
  obtain ⟨x, h1, h2, h3, O, Ψ, M, S₀, k1, k2, k3, k4⟩ := 
    (T.smoothIsoAt_θ hg hp₀).symm.exists_polar (T.continuousAt_θ hp₀) (x := x') h0 (Δ := 2) (by norm_num)
  refine ⟨x, h1, h2, h3, O, Ψ, M, S₀, k1, k2, k3, k4.mono fun p hp st hs hs' => ?_⟩
  have n1 : D.A.neckPt x (Ψ (T.θ p, st)) = D.family.𝒟.pos x (Ψ (T.θ p, st)) := D.isGluingData.neckPt_eq _ _
  have n2 : D'.A.neckPt x' st = D'.family.𝒟.pos x' st := D'.isGluingData.neckPt_eq _ _
  obtain ⟨b1, b2, b3, b4⟩ := hp st hs hs'
  exact ⟨b1, b2, n1 ▸ b3, (congrArg _ n1).trans (b4.trans (congrArg _ (congrArg _ n2.symm)))⟩

end DomainTransition

end GWMemoir.General
