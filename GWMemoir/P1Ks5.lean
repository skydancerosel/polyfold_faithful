import GWMemoir.P1Ks4
import GWMemoir.P1Kr1

/-!
# Theorem 1.12 for a compatible `J`, in terms of `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
genus `0`, three marked points, the target `(S², J)` with a smooth `J` compatible with `ω`, and the
class `[ℙ¹]`.  Let `ψ : (S², jStd) → (S², J)` be biholomorphic.

* `P1ksSpace`: the points of `Z` as the classes `[ψ ∘ α]`, which are all classes of stable maps;
* `P1ksBundle`: the points of `W` as the classes `[β, ζ]` of the stable maps `β` with a form `ζ` of
  class `(2, δ₀)` for `J`, and the section as `[β] ↦ [β, ∂̄_J β]`;
* `P1ksOr`: the orientation is the complex one for `J`;
* `P1ksFull`: these together with the conclusion `P1hqJ` of Theorem 1.12;
* **`p1ks_theorem_1_12_J`**: they hold for every `J` compatible with `ω` and every `ψ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {κ : Type} {Φ : κ → p1hmZCat.Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)

/-! ## 1. The space -/

/-- **`Z` consists of the classes `[ψ ∘ α]`**: every stable map of genus `0` with three marked
points and class `[ℙ¹]` is isomorphic to `ψ ∘ α` for an object `α` over the shrunk charts, `ψ ∘ α`
and `ψ ∘ β` are isomorphic only if `α` and `β` are, and `[α] ↦ [ψ ∘ α]` is a bijection of the points
of the space over the shrunk charts with the isomorphism classes of all these stable maps.  This is
a statement on the sets of points; the topology is not part of it. -/
def P1ksSpace : Prop :=
  (∀ β : StableMap omS2 3 3 p1zfd, β.dom.arithGenus = 0 → P1soClass β.dom β.u →
    ∃ a : P1khObj h T, Nonempty (β.Iso (p1hqPush U hJ a.1))) ∧
  (∀ a b : P1khObj h T, Nonempty ((p1hqPush U hJ a.1).Iso (p1hqPush U hJ b.1)) ↔
    Nonempty (a.1.Iso b.1)) ∧
  Bijective fun z => p1ksOrb U hJ (p1khJ h T z)

theorem p1kh_J_bijective : Bijective (p1khJ h T) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun a b e => ?_
    have e' : p1hmZCat.π (p1khIn h T a) = p1hmZCat.π (p1khIn h T b) := e
    obtain ⟨f⟩ := p1hm_π_iff.1 e'
    exact p1hm_π_iff.2 ⟨f⟩
  · intro y
    refine Quotient.inductionOn y fun β => ?_
    obtain ⟨a, ⟨f⟩⟩ := p1kh_exists_obj h T β
    exact ⟨p1khZPt h T a, p1hm_π_iff.2 ⟨f.symm⟩⟩

theorem p1ks_space : P1ksSpace U hJ h T := by
  refine ⟨fun β h1 h2 => ?_, fun a b => p1ks_iso_iff U hJ _ _,
    (p1ksOrb U hJ).bijective.comp (p1kh_J_bijective h T)⟩
  obtain ⟨α, ⟨f⟩, -⟩ := p1ks_exists_push U hJ ⟨β, p1hmZ_mem.2 ⟨h1, h2⟩⟩
  obtain ⟨a, ⟨g⟩⟩ := p1kh_exists_obj h T α
  exact ⟨a, ⟨f.trans (p1ksIso U hJ g)⟩⟩

/-! ## 2. The bundle -/

/-- **`W → Z` is the bundle `W_J` of the `(0,1)`-forms of class `(2, δ₀)` for `J`, with the section
`∂̄_J`.**  For a stable map `β` of genus `0` with three marked points and class `[ℙ¹]` let `S_J(β)`
be the linear space of these forms along `β` (`p1ksFib J β`; its elements are exactly the forms with
`P1ksClass J`).  There are linear isomorphisms `φ_α : W_α ≃ S_J(ψ ∘ α)` and a bijection `Θ` of the
points of `W` with the set `W_J` of the classes `[β, ζ]`, `ζ ∈ S_J(β)`, such that

* `φ_α(v) = dψ ∘ ξ` if and only if `v` represents the form `ξ` along `α`;
* the transition `W_α → W_β` is the pull-back `ζ ↦ ζ ∘ Tf⁻¹` for every isomorphism
  `f : ψ ∘ α ≅ ψ ∘ β`;
* `Θ` is `v ↦ [ψ ∘ α, φ_α(v)]` on `W_α`, and lies over `[α] ↦ [ψ ∘ α]`;
* the value of the section at `α` is the form `∂̄_J (ψ ∘ α)`, with the value `0` at the nodal
  points; so `Θ` carries the section to `[β] ↦ [β, ∂̄_J β]`.

The topologies of the fibres and of `W_J` are not part of the statement. -/
def P1ksBundle (k' : ℕ) (δ' : ℝ) : Prop :=
  (∀ β : p1hmZCat.Obj, ∀ ζ : Form E2 β.1.dom, ζ ∈ p1ksFib J β.1 ↔
    P1ksClass J β.1.dom β.1.u p1zfd ζ) ∧
  ∃ (φ : ∀ α : P1khObj h T, p1khV h T α ≃ₗ[ℝ] p1ksFib J (p1hqPush U hJ α.1))
    (Θ : P1khTot h T ≃ P1ksAll J),
    (∀ α v (ξ : p1wiFib α.1), P1khRepr h T α v ξ.1 ↔ (φ α v).1 = p1ksPost U hJ α.1 ξ.1) ∧
    (∀ α β (f : (p1hqPush U hJ α.1).Iso (p1hqPush U hJ β.1)) v,
      (φ β (p1khMu h T α β v)).1 = f.symm.φ.pullbackForm (φ α v).1) ∧
    (∀ α v, Θ (p1khTotPt h T α v) = p1ksMk (p1ksObj U hJ (p1khIn h T α)) (φ α v)) ∧
    (∀ z, p1ksPr (Θ z) = p1ksOrb U hJ (p1khJ h T (p1khProj h T z))) ∧
    (∀ α, (φ α (p1khDbar h T k' δ' α)).1 =
      p1wiOff (p1hqPush U hJ α.1).dom ((p1hqPush U hJ α.1).dbar J)) ∧
    ∀ α, Θ (p1khTotPt h T α (p1khDbar h T k' δ' α)) =
      p1ksSec hJ (p1ksOrb U hJ (p1khJ h T (p1khZPt h T α)))

theorem p1ks_bundle {k' : ℕ} {δ' : ℝ} (hM : P1khMemoir h T k' δ') (hW : P1khWhole h T k' δ') :
    P1ksBundle U hJ h T k' δ' := by
  obtain ⟨-, φ₀, -, a1, a2, -, -, -⟩ := hM
  obtain ⟨φ, Θ, b1, b2, b3, b4⟩ := hW
  have e : ∀ α v, φ₀ α v = φ α v := fun α v => ((a1 α v _).1 ((b1 α v _).2 rfl))
  have hd : ∀ α : P1khObj h T, (p1ksPost U hJ α.1 (φ α (p1khDbar h T k' δ' α)).1) =
      p1wiOff (p1hqPush U hJ α.1).dom ((p1hqPush U hJ α.1).dbar J) := fun α =>
    (congrArg (p1ksPost U hJ α.1) (b4 α)).trans (p1ksPost_off U hJ α.1)
  refine ⟨fun β ζ => p1ks_mem_fib hJ β.2 ζ,
    fun α => (φ α).trans (p1ksFibEquiv U hJ (p1khIn h T α).2), Θ.trans (p1ksAllEquiv U hJ),
    fun α v ξ => ?_, fun α β f v => ?_, fun α v => ?_, fun z => ?_, hd, fun α => ?_⟩
  · rw [b1]
    exact ⟨fun h => congrArg (fun ζ : p1wiFib α.1 => p1ksPost U hJ α.1 ζ.1) h,
      fun h => Subtype.ext ((p1ksPost U hJ α.1).injective h)⟩
  · obtain ⟨g, rfl⟩ := (U.isoEquiv hJ le_rfl p1hq_d_pos p1hq_d_le α.1 β.1).surjective f
    have h1 := a2 α β g v
    rw [e, e] at h1
    exact (congrArg (p1ksPost U hJ β.1) h1).trans (p1ksPost_pull U hJ g _)
  · exact congrArg (p1ksAllEquiv U hJ) (b2 α v)
  · obtain ⟨⟨β, ξ⟩, hp⟩ := Quotient.exists_rep (Θ z)
    have h1 := b3 z β ξ hp.symm
    change p1ksPr (p1ksAllEquiv U hJ (Θ z)) = _
    rw [h1, ← hp]
    rfl
  · have h1 := congrArg (p1ksAllEquiv U hJ) (b2 α (p1khDbar h T k' δ' α))
    refine h1.trans ?_
    exact congrArg (p1ksMk (p1ksObj U hJ (p1khIn h T α))) (Subtype.ext (hd α))

/-! ## 3. The orientation -/

/-- **The orientation `o` is the complex one for `J`**: it is complex at every map `ψ ∘ u` with
domain `S²` for the structure `J` on the evaluations and `ζ ↦ J ∘ ζ` on the fibre (`P1ksZNat`,
`P1ksFibJ`), and it is the only orientation with this property. -/
def P1ksOr {k' : ℕ} {δ' : ℝ} (o : P1hpZOr h T k' δ') : Prop :=
  P1ksZNat U hJ h T o ∧ (∀ o' : P1hpZOr h T k' δ', P1ksZNat U hJ h T o' → o' = o) ∧
    P1ksFibJ U hJ h T

theorem p1ks_or (hO : ∀ i, P1hpOr (A i).toB)
    (hI : ∀ i (x : (A i).toB.O), ∃ L, P1hpIsJ (A i).toB x L) {k' : ℕ} {δ' : ℝ}
    {o : P1hpZOr h T k' δ'} (ho : P1hpZNat h T o) : P1ksOr U hJ h T o :=
  ⟨(p1ks_nat_iff U hJ h T hO o).2 ho,
    fun _ ho' => p1hpZ_unique h T hO ((p1ks_nat_iff U hJ h T hO _).1 ho') ho,
    p1ksFibJ U hJ h T hI⟩

/-! ## 4. The theorem -/

/-- **Theorem 1.12 for `J` and `ψ`**, for an orientation `o` with the representation `r`: the points
of `Z` are the classes of all stable maps (`P1ksSpace`), `W → Z` with its section is the bundle of
the forms for `J` with `∂̄_J` (`P1ksBundle`), `o` is the complex orientation for `J` (`P1ksOr`), and
the integrals have the values of Theorem 1.12 for the evaluations of the maps `ψ ∘ u` (`P1hqJ`). -/
def P1ksFull (h : P1hmZH Φ A (6 : ℕ)) (T : P1hmShr Φ) {k' : ℕ} {δ' : ℝ} (o : P1hpZOr h T k' δ')
    (r : OrientationRep (p1hmZDbar h T k' δ')) : Prop :=
  P1ksSpace U hJ h T ∧ P1ksBundle U hJ h T k' δ' ∧ P1ksOr U hJ h T o ∧ P1hqJ h T r U hJ

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, the case `g = 0`, `m = 3`, `Q = S²`, `A = [ℙ¹]`, for
every smooth `J` compatible with `ω`, in terms of `J`**, for the weights `p1mob8CT.δ`.

There are locally finite shrinkings `T` of the family of charts.  For each of them there is an
orientation `o`, not depending on `J`, such that for every compatible `J` there are biholomorphic
`ψ : (S², jStd) → (S², J)`, and for each `ψ`:

1. `[α] ↦ [ψ ∘ α]` is a bijection of the points of `Z` with the isomorphism classes of all stable
   maps of genus `0`, with three marked points and class `[ℙ¹]` (`P1ksSpace`);
2. through it `W → Z` is, as a set with linear fibres, the bundle of the pairs of a stable map `β`
   and a `(0,1)`-form of class `(2, δ₀)` for `J` along `β`, and the section is `β ↦ ∂̄_J β`
   (`P1ksBundle`);
3. `o` is the only orientation which is complex for `J` at all smooth maps with domain `S²`
   (`P1ksOr`);
4. `∂Z = ∅`, the solution set is compact, the index is `6`, the section vanishes exactly at the
   `J`-holomorphic maps, and the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the solution sets of
   the admissible perturbations is `∫α₁ · ∫α₂ · ∫α₃` (`P1hqJ`).

The topology and the polyfold structure of `Z` and `W` are those for `jStd`, carried by `ψ`.  That
`u ↦ ψ ∘ u` preserves them on the space of all stable maps is not stated here; for `Z` it is
`p1ks_diff` in `GWMemoir.P1Ks13`. -/
theorem p1ks_theorem_1_12_J :
    Nonempty (P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) ∧
    ∀ (T : P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) (k' : ℕ) (δ' : ℝ),
      ∃ (o : P1hpZOr p1kr_input.zh T k' δ') (ho : P1hpZNat p1kr_input.zh T o),
        ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
          Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
            P1ksFull U ((p1jc_tame_iff J).2 hJ) p1kr_input.zh T o
              (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho) := by
  obtain ⟨h1, h2⟩ := p1kr_theorem_1_12
  refine ⟨h1, fun T k' δ' => ?_⟩
  obtain ⟨hM, hW, o, ho, -, -, h3⟩ := (h2 T).2 k' δ'
  refine ⟨o, ho, fun J hJ => ⟨(h3 J hJ).1, fun U => ⟨p1ks_space U _ _ T,
    p1ks_bundle U _ _ T hM hW, p1ks_or U _ _ T p1kr_input.or (fun i x => p1keBd_isJ i x) ho,
    (h3 J hJ).2 U⟩⟩⟩

end GWMemoir
