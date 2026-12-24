import GWMemoir.General.CompactnessPresentationNecks
import GWMemoir.General.CompactnessRefinement
import GWMemoir.General.DomainFamilyGluedIsomorphisms

/-!
# The change of the discs in a presentation by glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.13, §2.1 and Remark 4.10.  Let `Y_n` be
noded surfaces which are presented as glued surfaces of `X`, with a small disk structure `𝒟`, parameters `c_n → 0` and
structures `k_n → j`.  Let `𝒟₁` be another small disk structure and `v ↦ J(v)` an effective family of structures with
`J(0) = j` which are equal to `j` on the discs of `𝒟₁`.  Then the `Y_n`, `n` large, are glued surfaces for `𝒟₁` with the
structures `J(v_n)`, `v_n → 0`, and the change of the presentation converges to the identity.  The convergence of maps on
the `Y_n` does not depend on the presentation.

## Main results

* `GluedPresentation.shift`: the presentation of the sequence without its first terms.
* **`GluedPresentation.exists_change`**: the change of the discs and of the structures.
* `GluedPresentation.ConvTo.shift`, **`GluedPresentation.ConvTo.of_closeTo`**: the convergence of maps.
* **`changesPresentations`**: the statement `ChangesPresentations`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {Y : ℕ → NodalSurface m}

namespace GluedPresentation

/-- The presentation of the sequence `Y_{n+N}`. -/
def shift (P : GluedPresentation X Y) (N : ℕ) : GluedPresentation X fun n => Y (n + N) where
  𝒟 := P.𝒟
  c n := P.c (n + N)
  k n := P.k (n + N)
  agrees n := P.agrees (n + N)
  iso n := P.iso (n + N)
  c_lim x := (P.c_lim x).comp (tendsto_add_atTop_nat N)
  k_lim := P.k_lim.comp (tendsto_add_atTop_nat N)

lemma toY_shift (P : GluedPresentation X Y) (N n : ℕ) (p : X.S) : (P.shift N).toY n p = P.toY (n + N) p := rfl

/-- The parameters converge to `0`. -/
lemma tendsto_c (P : GluedPresentation X Y) : Tendsto P.c atTop (𝓝 0) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a ∈ nodalPts X := ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩
    have h1 : nodeOf ⟨a, ha⟩ = ⟨s(a, b), he⟩ :=
      Subtype.ext (X.disjoint _ (nodeOf ⟨a, ha⟩).2 _ he a (mem_nodeOf _) (Sym2.mem_mk_left _ _))
    have h2 := P.c_lim ⟨a, ha⟩
    refine h2.congr fun n => ?_
    change (P.c n).1 (nodeOf ⟨a, ha⟩) = _
    rw [h1]

/-- **The change of the discs and of the structures.** -/
theorem exists_change (P : GluedPresentation X Y) (𝒟₁ : SmallDiskStructure X) {Z : Set X.S} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Js : F → AlmostComplexStructure E2 X.S)
    (hZ : Z.Finite) (hnod : nodalPts X ⊆ Z) (hmk : ∀ i, X.marked i ∈ Z) (hJ0 : Js 0 = X.j)
    (hJ : ∀ᶠ v in 𝓝 (0 : F), SmoothJ Js v) (hrep : Represents Z (ksHalf Js hJ.self_of_nhds))
    (hag : ∀ᶠ v in 𝓝 (0 : F), 𝒟₁.AgreesOn (Js v)) :
    ∃ (N : ℕ) (v : ℕ → F) (P₁ : GluedPresentation X fun n => Y (n + N)), P₁.𝒟 = 𝒟₁ ∧ (∀ n, P₁.k n = Js (v n)) ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ z ∈ Z, z ∉ P.𝒟.union → ∀ n, P₁.toY n z = P.toY (n + N) z) ∧
      (∀ n x, (P₁.c n).at' x = 0 ↔ (P.c (n + N)).at' x = 0) ∧ (P.shift N).CloseTo P₁ := by
  haveI : Nonempty X.S := (SmallDiskStructure.dom_nonempty (𝒟 := P.𝒟) (c := 0)).to_type
  set τ : ℕ → GluePar P.𝒟 := fun n => (⟨P.k n, P.agrees n⟩, P.c n) with hτ
  set t₀ : GluePar P.𝒟 := (⟨X.j, SmallDiskStructure.agreesOn_j⟩, 0) with ht₀
  have hτl : Tendsto τ atTop (𝓝 t₀) := (tendsto_subtype_rng.2 P.k_lim).prodMk_nhds P.tendsto_c
  obtain ⟨ν, lam, c', f, hν0, hf0, hg⟩ := exists_isomorphisms_glued (𝒟 := P.𝒟) (𝒟₁ := 𝒟₁) hZ hnod hmk hJ0 hJ hrep
    hag (t₀ := t₀) rfl rfl
  have hg0 := hg.self_of_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hτl.eventually hg)
  have hG : ∀ n, IsGluedGermAt P.𝒟 𝒟₁ Z Js ν lam c' f (τ (n + N)) := fun n => hN _ (Nat.le_add_left _ _)
  have hs : Tendsto (fun n => τ (n + N)) atTop (𝓝 t₀) := hτl.comp (tendsto_add_atTop_nat N)
  choose hA Φ hΦ using fun n => (hG n).iso
  have hv : Tendsto (fun n => ν (τ (n + N))) atTop (𝓝 0) := hν0 ▸ hg0.continuousAt.tendsto.comp hs
  have hpar : ∀ n x, (c' (τ (n + N))).at' x = (P.c (n + N)).at' x * lam (τ (n + N)) (nodeOf x) := fun n x =>
    (hG n).par (nodeOf x)
  have hc'0 : ∀ x, (c' t₀).at' x = 0 := fun x => by
    refine (hg0.par (nodeOf x)).trans ?_
    change (0 : PlumbingPar X).1 _ * _ = 0
    exact zero_mul _
  set P₁ : GluedPresentation X fun n => Y (n + N) :=
    { 𝒟 := 𝒟₁
      c := fun n => c' (τ (n + N))
      k := fun n => Js (ν (τ (n + N)))
      agrees := hA
      iso := fun n => (Φ n).symm.trans (P.iso (n + N))
      c_lim := fun x => by
        have h1 : Tendsto (fun n => lam (τ (n + N)) (nodeOf x)) atTop (𝓝 (lam t₀ (nodeOf x))) :=
          ((continuous_apply (nodeOf x)).tendsto _).comp (hg0.continuousAt_lam.tendsto.comp hs)
        have h2 := ((P.c_lim x).comp (tendsto_add_atTop_nat N)).mul h1
        rw [zero_mul] at h2
        exact h2.congr fun n => (hpar n x).symm
      k_lim := by
        rw [← hJ0]
        exact (SmoothJ.continuousAt hJ.self_of_nhds).tendsto.comp hv } with hP₁
  have key : ∀ n (p q : X.S), 𝒟₁.proj (c' (τ (n + N))) q = f (τ (n + N)) (P.𝒟.proj (P.c (n + N)) p) →
      P₁.toY n q = P.toY (n + N) p := fun n p q h => by
    change (P.iso (n + N)).φ ((Φ n).φ.symm (𝒟₁.proj (c' (τ (n + N))) q)) = _
    rw [h, ← hΦ n, Diffeomorph.symm_apply_apply]; rfl
  refine ⟨N, fun n => ν (τ (n + N)), P₁, rfl, fun n => rfl, hv, fun z hz hzu n => ?_, fun n x => ?_, fun p hp => ?_⟩
  · exact key n z z ((hG n).fix z hz fun x hx => hzu (SmallDiskStructure.mem_union.2 ⟨x, hx⟩)).symm
  · change (c' (τ (n + N))).at' x = 0 ↔ _
    rw [hpar, mul_eq_zero, or_iff_left ((hG n).ne _)]
  · obtain ⟨F, h1, h2, h3⟩ := hg0.coreContinuousAt p (fun x h0 => absurd rfl h0) hp
    have h4 : F (t₀, p) = p := by
      obtain ⟨a1, a2⟩ := h3.self_of_nhds
      have a3 : 𝒟₁.proj (c' t₀) (F (t₀, p)) = 𝒟₁.proj (c' t₀) p := a2.trans (hf0 p)
      rcases (SmallDiskStructure.proj_eq_iff a1 (fun x h0 => absurd (hc'0 x) h0)).1 a3 with h | ⟨x, h⟩
      · exact h
      · exact absurd (hc'0 x) h.1
    have h5 : Tendsto (fun z : ℕ × X.S => (τ (z.1 + N), z.2)) (atTop ×ˢ 𝓝 p) (𝓝 (t₀, p)) :=
      ((hs.comp tendsto_fst).prodMk_nhds tendsto_snd)
    refine ⟨fun z => F (τ (z.1 + N), z.2), ?_, ?_⟩
    · have := h1.tendsto.comp h5
      rwa [h4] at this
    · filter_upwards [h5.eventually h3] with z hz using key z.1 z.2 _ hz.2

end GluedPresentation

/-! ## The convergence of maps -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

namespace GluedPresentation

variable {P : GluedPresentation X Y} {U : ∀ n, (Y n).S → Q} {V : X.S → Q}

lemma ConvTo.shift (h : P.ConvTo om J U V) (N : ℕ) : (P.shift N).ConvTo om J (fun n => U (n + N)) V where
  conv p hp := (h.conv p hp).comp_index (tendsto_add_atTop_nat N)
  neck x := (h.neck x).comp (tendsto_add_atTop_nat N)

/-- **The convergence of maps does not depend on the presentation.** -/
theorem ConvTo.of_closeTo {P₁ : GluedPresentation X Y} (h : P.ConvTo om J U V) (hc : P.CloseTo P₁)
    (hU : ∀ n φ, P1soHolChart (Y n) φ → IsJHol J (fun z => U n (φ.symm z)) φ.target) : P₁.ConvTo om J U V where
  conv p hp := hc.smoothConvAt hp (h.conv p hp)
  neck x := hc.limMass hU h.neck x

end GluedPresentation

/-- **The change of the presentation.** -/
theorem changesPresentations : ChangesPresentations om J m := by
  intro X Y P 𝒟₁ Z F _ _ _ Js hZ hnod hmk hJ0 hJ hrep hag
  obtain ⟨N, v, P₁, h1, h2, h3, h4, -, h5⟩ := P.exists_change 𝒟₁ Js hZ hnod hmk hJ0 hJ hrep hag
  exact ⟨N, v, P₁, h1, h2, h3, fun z hz hzu => Eventually.of_forall (h4 z hz hzu), fun U V K hU hP =>
    (hP.shift N).of_closeTo h5 fun n => hU.hol (n + N)⟩

end GWMemoir.General
