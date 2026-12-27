import SFT.Filler.SectionFredholmFibre
import SFT.Filler.SectionFredholmGerm

/-!
# The Cauchy–Riemann section is an sc-Fredholm germ at the centre if the filled section is conjugate to a basic germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 3.1.11 and 3.6.3.

* `hatPar_eq_aK`: the gluing parameter of a neck of `C.fwd (inclK p)` is the one of its pair.
* `RetractBundle.fibLin_of_isFibRead`: a map `(u, ξ) ↦ (τ(u), A(u) ξ)` is linear on the fibres.
* `scDeriv_kfix_injective`: the linearization of the retraction `kfix` at the centre is injective: it keeps the parameters and is the identity for `r = 0`, `a = 0`.
* **`IsFilledSection.isScFredholmGermTame_hat`**: the Cauchy–Riemann section in the bundle with the fibres given by `HatEq` is an sc-Fredholm germ at the centre, if `v ↦ g(c + v) - s₁(v)`, `g = Θ' f`, is conjugate to a basic germ
  for an sc⁺-section `s₁` with `s₁(0) = g(c)`.
* **`IsFilledSection.isScFredholmGermTame_model_of_scPlus`**, **`IsFilledSection.isScFredholmGermTame_model`** (`s₁` constant): the same for the Cauchy–Riemann section `D.s` of the strong bundle over the space `X.O` of the chart, at `X.center`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

namespace RetractBundle

variable {E E' F F' : ScBanach} {C O : Set (E 0)} {C' O' : Set (E' 0)} {D : RetractBundle E F C O} {D' : RetractBundle E' F' C' O'}

/-- **Linearity on the fibres** of a map which reads `(u, ξ) ↦ (τ(u), A(u) ξ)`. -/
theorem fibLin_of_isFibRead {τ : ULift.{1} O → ULift.{1} O'} {A : E 0 → F 0 →L[ℝ] F' 0} {M : D.Total → D'.Total} {U : Set (ULift.{1} O)} (hM : IsFibRead D D' τ A M U) : G2cFibLin D.proj D'.proj τ M U := by
  intro x hx
  have hp : ∀ k : D.proj ⁻¹' {x}, D.proj k.1 ∈ U := fun k => by rw [show D.proj k.1 = x from k.2]; exact hx
  have hv : ∀ k : D.proj ⁻¹' {x}, D'.proj (M k) = τ x := fun k => (hM.proj (hp k)).trans (congrArg τ k.2)
  have hext : ∀ a b : D'.proj ⁻¹' {τ x}, (a.1.down.1).2 = (b.1.down.1).2 → a = b := fun a b h => (D'.fibEquiv _).injective (Subtype.ext h)
  have L := D.isLinearMap_fib x
  have L' := D'.isLinearMap_fib (τ x)
  have hs : ∀ k : D.proj ⁻¹' {x}, ((fiberMapOf D.proj D'.proj M hv k).1.down.1).2 = A x.down.1 (k.1.down.1).2 := fun k => by
    refine (congrArg Prod.snd (hM k.1 (hp k))).trans ?_
    exact congrArg (fun z : ULift.{1} O => A z.down.1 (k.1.down.1).2) (show D.proj k.1 = x from k.2)
  refine ⟨hv, fun a b => hext _ _ ?_, fun t a => hext _ _ ?_⟩
  · exact (hs (a + b)).trans ((congrArg (A x.down.1) (L.map_add a b)).trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) (hs a) (hs b)).symm.trans (L'.map_add _ _).symm)))
  · exact (hs (t • a)).trans ((congrArg (A x.down.1) (L.map_smul t a)).trans ((map_smul _ _ _).trans ((congrArg (t • ·) (hs a)).symm.trans (L'.map_smul _ _).symm)))

variable (D) in
/-- **The section `u ↦ (u, s(u))` of `K → O` is an sc-Fredholm germ at `c`** (HWZ, Definition 3.6.3, with a tame strong bundle chart). -/
def IsFredholmGermAt (s : E 0 → F 0) (c : E 0) : Prop :=
  ∃ (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) (hc : c ∈ O), ∀ o : O, (D.bundle o).IsScFredholmGermTame (D.sec hs) (ULift.up ⟨c, hc⟩)

/-- **Invariance under a change of the fibres**: if `ξ ↦ A(u) ξ` is an isomorphism `D → D'`, then `s` is an sc-Fredholm germ if `u ↦ A(u) s(u)` is one. -/
theorem IsFibIso.isFredholmGermAt {D₂ : RetractBundle E F' C O} {A : E 0 → F 0 →L[ℝ] F' 0} {B : E 0 → F' 0 →L[ℝ] F 0} (hi : D.IsFibIso D₂ A B) {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) {c : E 0}
    (h : D₂.IsFredholmGermAt (fun u => A u (s u)) c) : D.IsFredholmGermAt s c := by
  obtain ⟨hs', hc, h⟩ := h
  refine ⟨hs, hc, fun o => ?_⟩
  obtain ⟨M, m1, -, -, m4⟩ := hi o
  have hM : IsFibRead D D₂ id A M univ := fun k _ => m1 k
  let L := m4.toLocalIso (fibLin_of_isFibRead hM)
  refine L.isScFredholmGermTame (g2c_eqOn_of_comm L (fun _ => rfl) fun x _ => ?_) (fun _ => rfl) (mem_univ _) (h o)
  exact ULift.ext _ _ (Subtype.ext (m1 (D.sec hs x)))

/-- **Invariance under a local isomorphism over a change of the base**: if `(p, ξ) ↦ (g(p), ξ)` is an isomorphism of `D'` onto the part of `D` over `V`, then `s` is an sc-Fredholm germ at `g(c)` if `s ∘ g` is one at `c`. -/
theorem IsLocIsoOver.isFredholmGermAt {D₂ : RetractBundle E' F C' O'} {g : E' 0 → E 0} {V : Set (E 0)} (hi : D₂.IsLocIsoOver D g V) {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) {c : E' 0}
    (hc₀ : g c ∈ O) (h : D₂.IsFredholmGermAt (fun p => s (g p)) c) : D.IsFredholmGermAt s (g c) := by
  obtain ⟨hs', hc, h⟩ := h
  refine ⟨hs, hc₀, fun o₀ => ?_⟩
  obtain ⟨τ, Θ, t1, t2, t3⟩ := hi ⟨c, hc⟩ o₀
  have hM : IsFibRead D₂ D τ (fun _ => ContinuousLinearMap.id ℝ (F 0)) Θ univ := fun k _ => by rw [t2 k, t1]; rfl
  let L := t3.toLocalIso (fibLin_of_isFibRead hM)
  let x : ULift.{1} O' := ULift.up ⟨c, hc⟩
  have hx : L.ϕ x = ULift.up ⟨g c, hc₀⟩ := ULift.ext _ _ (Subtype.ext (t1 x))
  have hcm : ∀ x ∈ (univ : Set (ULift.{1} O')), L.Φ (D₂.sec hs' x) = D.sec hs (L.ϕ x) := fun x _ => by
    refine ULift.ext _ _ (Subtype.ext ((t2 _).trans ?_))
    change (g x.down.1, s (g x.down.1)) = ((τ x).down.1, s (τ x).down.1)
    rw [t1]
  have h1 := g2c_comm_symm L (fun _ => rfl) hcm
  have hV := L.base.mapsTo (mem_univ x)
  have h2 : L.symm.ϕ (L.ϕ x) = x := L.base.left_inv x (mem_univ _)
  rw [← hx]
  refine L.symm.isScFredholmGermTame (g2c_eqOn_of_comm L.symm (fun _ => rfl) h1) (fun _ => rfl) hV ?_
  rw [h2]
  exact h ⟨c, hc⟩

end RetractBundle

namespace Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- **The gluing parameter of the neck `i`** is the one of its pair. -/
theorem hatPar_eq_aK (i : (NodedSurface.sigma X.Y).nodes) (p : (KSrc X 𝒜 h) 0) : hatPar (C.fwd (inclK p)).1 i = aK C (pairOf X i) p := by
  obtain ⟨i', σ, h1, -, h3⟩ := exists_sides C (pairOf X i)
  obtain ⟨b, hb⟩ := pairOf_spec X i false
  have h4 : (X.𝓕.𝔅.necks X.hB).pt (i', xor σ b) = (X.𝓕.𝔅.necks X.hB).pt (i, false) := (h1 b).trans hb
  have h5 : i' = i := by
    by_contra hc
    have he : neckPt X i' (xor σ b) (0, 0) = neckPt X i false (0, 0) := congrArg (fun x => (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) (0, 0)) h4
    refine Set.disjoint_left.1 ((X.𝓕.𝔅.necks X.hB).disj (i', xor σ b) (i, false) fun h => hc (congrArg Prod.fst h)) (polar_mem_disc _ (show (0 : ℝ) ≤ ((0, 0) : ℝ × ℝ).1 from le_rfl)) ?_
    change neckPt X i' (xor σ b) (0, 0) ∈ _
    rw [he]; exact polar_mem_disc _ (show (0 : ℝ) ≤ ((0, 0) : ℝ × ℝ).1 from le_rfl)
  subst h5
  exact h3 p

/-! ## 1. The retraction near the centre -/

lemma kcen_add_mem (v : (KSrc X 𝒜 h) 0) : kcen X 𝒜 h + v ∈ kquad X 𝒜 h ↔ v ∈ kquad X 𝒜 h := forall_congr' fun m => by
  have h1 : (kcen X 𝒜 h + v).1.1 m = 0 + v.1.1 m := rfl
  rw [h1, zero_add]

/-- With the parameters `r = 0`, `a = 0` every point is in the model. -/
lemma mem_kcore_of_zero {p : (KSrc X 𝒜 h) 0} (h1 : p.1.1 = 0) (h2 : p.1.2.1 = 0) : p ∈ C.kcore :=
  ⟨fun m => by rw [h1]; exact le_rfl, fun j => by rw [h1, h2]; exact C.crE_zero _ j⟩

variable (X 𝒜 h) in
/-- The projection `((r, a, k), v) ↦ ((r, a, 0), v)` to the parameters. -/
def parOp : ScOperator (KSrc X 𝒜 h) (KSrc X 𝒜 h) where
  lvl m := ((ContinuousLinearMap.id ℝ (Fin X.B.top → ℝ)).prodMap ((ContinuousLinearMap.id ℝ (FloorNode X.B → ℂ)).prodMap (0 : (kerSp X 𝒜 h) m →L[ℝ] (kerSp X 𝒜 h) m))).prodMap (ContinuousLinearMap.id ℝ X.𝓕.DefPar)
  incl_comm m _ := Prod.ext (Prod.ext rfl (Prod.ext rfl (map_zero ((kerSp X 𝒜 h).incl m)))) rfl

variable (X 𝒜 h) in
/-- The projection `((r, a, k), v) ↦ ((0, 0, k), 0)` to the sections. -/
def secOp : ScOperator (KSrc X 𝒜 h) (KSrc X 𝒜 h) where
  lvl m := ((0 : (Fin X.B.top → ℝ) →L[ℝ] (Fin X.B.top → ℝ)).prodMap ((0 : (FloorNode X.B → ℂ) →L[ℝ] (FloorNode X.B → ℂ)).prodMap (ContinuousLinearMap.id ℝ ((kerSp X 𝒜 h) m)))).prodMap (0 : X.𝓕.DefPar →L[ℝ] X.𝓕.DefPar)
  incl_comm _ _ := Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) rfl

lemma parOp_apply (p : (KSrc X 𝒜 h) 0) : parOp X 𝒜 h 0 p = ((p.1.1, p.1.2.1, 0), p.2) := rfl

lemma secOp_apply (p : (KSrc X 𝒜 h) 0) : secOp X 𝒜 h 0 p = ((0, 0, p.1.2.2), 0) := rfl

/-- **The linearization of `kfix` at the centre is injective.** -/
theorem scDeriv_kfix_injective (r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) {V : Set ((KSrc X 𝒜 h) 0)} (hV : IsOpen V) (hU : r.U = V ∩ kquad X 𝒜 h) (hr : ∀ p, r p = kfix C p) (hR : r.retract = r.U ∩ C.kcore)
    (hcr : kcen X 𝒜 h ∈ r.retract) (v : (KSrc X 𝒜 h) 0) (hv : scDeriv (trRetr r kcen_mem_smooth kcen_add_mem).U (trRetr r kcen_mem_smooth kcen_add_mem) (0 : (KSrc X 𝒜 h) 1) v = 0) : v = 0 := by
  refine scDeriv_trRetr_injective r kcen_mem_smooth kcen_add_mem hcr (parOp X 𝒜 h) (secOp X 𝒜 h) (fun u _ => ?_) (fun v hv => ?_) (fun w => ?_) hv
  · rw [hr u, parOp_apply, parOp_apply]; rfl
  · rw [parOp_apply] at hv
    have h1 : v.1.1 = 0 := congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.1) hv
    have h2 : v.1.2.1 = 0 := congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.2.1) hv
    have h3 : v.2 = 0 := congrArg (fun q : (KSrc X 𝒜 h) 0 => q.2) hv
    rw [secOp_apply]
    exact Prod.ext (Prod.ext h1.symm (Prod.ext h2.symm rfl)) h3.symm
  · have hc : kcen X 𝒜 h ∈ V := by rw [hR, hU] at hcr; exact hcr.1.1
    have h1 : Tendsto (fun t : ℝ => kcen X 𝒜 h + t • secOp X 𝒜 h 0 w) (𝓝[>] 0) (𝓝 (kcen X 𝒜 h)) := by
      have h2 : Continuous fun t : ℝ => kcen X 𝒜 h + t • secOp X 𝒜 h 0 w := continuous_const.add (continuous_id.smul continuous_const)
      have h3 := h2.tendsto 0
      rw [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (hV.mem_nhds hc)] with t ht
    have e1 : (kcen X 𝒜 h + t • secOp X 𝒜 h 0 w).1.1 = 0 := (congrArg₂ (· + ·) (rfl : (kcen X 𝒜 h).1.1 = 0) (smul_zero t)).trans (add_zero 0)
    have e2 : (kcen X 𝒜 h + t • secOp X 𝒜 h 0 w).1.2.1 = 0 := (congrArg₂ (· + ·) (rfl : (kcen X 𝒜 h).1.2.1 = 0) (smul_zero t)).trans (add_zero 0)
    rw [hR, hU]
    exact ⟨⟨ht, fun m => by rw [e1]; exact le_rfl⟩, mem_kcore_of_zero e1 e2⟩

/-! ## 2. The germ in the bundle with the fibres given by `HatEq` -/

variable {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W W₀ : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The Cauchy–Riemann section is an sc-Fredholm germ at the centre, in the coordinates by sections.** Let `f` be a filled section, `g = Θ' f`, and suppose that `v ↦ g(c + v) - s₁(v)`
is conjugate to a basic germ near `0`, for an sc⁺-section `s₁` with `s₁(0) = f(c)`. Let `𝓜` be a
strong bundle over the model near the centre whose fibre over `p` consists of the forms with `HatEq` on all necks with `a ≠ 0` (`SecCoord.exists_bundle_hat`). Then `p ↦ A(p) s(p)` is an sc-Fredholm germ at the centre `c`, in a tame
strong bundle chart; the filled version is `v ↦ f(c + v)`, the sc⁺-section `v ↦ Θ(c + v) s₁(v)`. -/
theorem IsFilledSection.isScFredholmGermTame_hat (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀)
    {s₁ : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0} (hs₁ : IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) s₁)
    (h01 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ 0) = f (kcen X 𝒜 h))
    (hg : IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v))
    {V O : Set ((KSrc X 𝒜 h) 0)} (hV : IsOpen V) (hO : O = V ∩ kquad X 𝒜 h ∩ C.kcore) (hc : kcen X 𝒜 h ∈ O) (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O)
    (hfib : ∀ (p : O) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
      ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η))
    (hs : ∀ u ∈ O, 𝓜.R (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) = (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u))))) :
    𝓜.IsFredholmGermAt (fun p => Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) (kcen X 𝒜 h) := by
  obtain ⟨W₁, a1, a2, a3⟩ := exists_gaugeDom C (Fc.s₀ + 3)
  obtain ⟨W₂, b1, b2, b3, b4⟩ := hf.exists_mem_kcore
  have hcV : kcen X 𝒜 h ∈ V := by rw [hO] at hc; exact hc.1.1
  have hW₃ := hW₀.inter a1
  obtain ⟨r, Wr, r1, r2, r3, r4, r5, -, r7, r8, -⟩ := exists_retraction_fix (C := C) (((hW₃.inter b2).inter hV).mem_nhds ⟨⟨⟨hcW₀, a2⟩, b3⟩, hcV⟩)
  have hrO : r.retract ⊆ O := fun p hp => by
    rw [r8, r2] at hp
    rw [hO]; exact ⟨⟨(r4 hp.1.1).2, hp.1.2⟩, hp.2⟩
  have hrU : r.U ∩ O ⊆ r.retract := fun p hp => by
    rw [r8]; have h1 := hp.2; rw [hO] at h1; exact ⟨hp.1, h1.2⟩
  have hU : (trRetr r kcen_mem_smooth kcen_add_mem).U ⊆ {v | kcen X 𝒜 h + v ∈ W₀ ∩ W₁} ∩ kquad X 𝒜 h := fun v hv => by
    have h1 : kcen X 𝒜 h + v ∈ r.U := hv
    rw [r2] at h1
    exact ⟨(r4 h1.1).1.1, (kcen_add_mem v).1 h1.2⟩
  have h0 := zero_mem_trRetr r kcen_mem_smooth kcen_add_mem r7
  have hr0 := (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  -- the conjugation
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW₀
  obtain ⟨q3, q4⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW₃
  have hz : ∀ {S : Set ((KSrc X 𝒜 h) 0)}, kcen X 𝒜 h ∈ S → (0 : (KSrc X 𝒜 h) 0) ∈ {v | kcen X 𝒜 h + v ∈ S} ∩ kquad X 𝒜 h := fun hS => ⟨(congrArg (· ∈ _) (add_zero (kcen X 𝒜 h))).mpr hS, fun _ => le_rfl⟩
  have hd : ∀ p ∈ (W₀ ∩ W₁) ∩ kquad X 𝒜 h, GaugeDom C (Fc.s₀ + 3) p := fun p hp => a3 p ⟨hp.1.2, hp.2⟩
  have g1 := hg.of_subset q1 (hz hcW₀) q3 (fun v hv => ⟨hv.1.1, hv.2⟩) (hz ⟨hcW₀, a2⟩)
  have g2 := (G.isConjugateToBasicGerm hW₃ le_rfl hd q3 (hz ⟨hcW₀, a2⟩) kcen_mem_smooth q4 g1).of_subset q3 (hz ⟨hcW₀, a2⟩) hr0 hU h0
  -- the sc⁺-section
  have hU' : (trRetr r kcen_mem_smooth kcen_add_mem).U ⊆ {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h := fun v hv => ⟨(hU hv).1.1, (hU hv).2⟩
  have hs₂ := G.isScSmooth_tgt_one (c := kcen X 𝒜 h) hW₃ (fun p hp => (hd p hp).1) hr0 kcen_mem_smooth (fun v hv => q4 (hU hv)) (hs₁.of_subset hr0.isScDomain hU')
  have hcomm : ∀ v, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (G.tgt (kcen X 𝒜 h + v) 1 (s₁ v)) = G.tgt (kcen X 𝒜 h + v) 0 (((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v)) := fun v => (G.tgt _).toBase_comm 1 (s₁ v)
  refine ⟨hs, hc, fun o₀ => 𝓜.isScFredholmGermTame_of_filled r kcen_mem_smooth kcen_add_mem hrO r7 hrU o₀ hs (f := f) (hf.smooth.of_subset r.isScDomain fun p hp => ?_) (fun p hp => ?_) (fun p hp e => ?_)
    (scDeriv_kfix_injective r r1 r2 r5 r8 r7) (fun ξ => ?_) hs₂ ?_ ?_ (fun p hp => ?_) ?_⟩
  · rw [r2] at hp; exact ⟨b1 (r4 hp.1).1.2, hp.2⟩
  · rw [r8, r2] at hp; exact hf.eq_sec p ⟨b1 (r4 hp.1.1).1.2, hp.2⟩
  · have h1 : r p ∈ O := hrO (r.apply_mem_retract hp)
    have h2 : f p ∈ 𝓜.fib ⟨r p, h1⟩ := by have h3 := 𝓜.gam_mem' h1 (f p); rwa [e] at h3
    have h3 := (hfib _ _).1 h2
    have hp' : p ∈ Wr ∩ kquad X 𝒜 h := by rw [← r2]; exact hp
    rw [r8]
    refine ⟨hp, b4 p ⟨(r4 hp'.1).1.2, hp'.2⟩ fun i hi => ?_⟩
    have h4 : hatPar (C.fwd (inclK (r p))).1 i = hatPar (C.fwd (inclK p)).1 i := by rw [hatPar_eq_aK, hatPar_eq_aK, r5 p]; exact (neckG_kfix p _).1
    have h5 := h3 i (by change hatPar (C.fwd (inclK (r p))).1 i ≠ 0; rw [h4]; exact hi)
    change HatEq X.β (hatPar (C.fwd (inclK (r p))).1 i) _ _ at h5
    rwa [h4] at h5
  · exact 𝓜.gam_fib (u := ⟨kcen X 𝒜 h, hc⟩) ((hfib _ _).2 fun i hi => absurd ((hatPar_eq_aK i _).trans (aK_kcen _)) hi)
  · rw [hcomm, add_zero, h01]; exact (G.tgt_kcen 0 _).1
  · simp only [hcomm]; exact g2
  · rw [hO] at hp; exact hp.1.2
  · refine (isTameWith_of_coord (trRetr r kcen_mem_smooth kcen_add_mem) fun v _ => ?_).isTame quadrant_assoc
    change (r (kcen X 𝒜 h + v) - kcen X 𝒜 h).1.1 = v.1.1
    rw [r5]
    exact add_sub_cancel_left (kcen X 𝒜 h).1.1 v.1.1

/-! ## 3. The germ in the strong bundle over the space of the chart -/

/-- **The Cauchy–Riemann section is an sc-Fredholm germ at the centre** (HWZ, Definitions 3.1.11 and 3.6.3; Fish–Hofer, §18.3), as a section of the strong bundle over the space `X.O` of the chart, if for a filled section `f` and
`g = Θ' f` an sc⁺-section `s₁` with `s₁(0) = f(c) = g(c)` the map `v ↦ g(c + v) - s₁(v)` is conjugate to a basic germ near `0` in the partial quadrant `{r ≥ 0}`; `c` is the centre in the coordinates by sections. -/
theorem IsFilledSection.isScFredholmGermTame_model_of_scPlus (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀)
    {s₁ : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0} (hs₁ : IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) s₁)
    (h01 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ 0) = f (kcen X 𝒜 h))
    (hg : IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v)) (o₀ : X.O) :
    (D.model.bundle o₀).IsScFredholmGermTame (D.model.sec D.model_sec) (ULift.up ⟨X.center, X.center_mem⟩) := by
  obtain ⟨R, 𝒱, 𝓑, 𝓜, hO, -, -, r3, r4, -, -, -, v4, -, -, -, b2, b3, m1, m2, m3⟩ := C.exists_bundle_hat Fc D (Filter.univ_mem)
  obtain ⟨-, V, hV, eV⟩ := R.relOpen
  have h1 := hf.isScFredholmGermTame_hat G hW₀ hcW₀ hs₁ h01 hg hV (by rw [r3, eV]) r4 𝓜 m1 m3.choose
  have h2 := m2.isFredholmGermAt b3.choose h1
  have h3 := b2.isFredholmGermAt D.model_sec (c := kcen X 𝒜 h) (by rw [v4]; exact X.center_mem) h2
  rw [v4] at h3
  obtain ⟨_, _, h4⟩ := h3
  exact h4 o₀

/-- **The case of the constant section `s₁ = g(c)`**: the Cauchy–Riemann section is an sc-Fredholm germ at the centre, as a section of the strong bundle over the space `X.O` of the chart, if for a filled section `f` and
`g = Θ' f` the map `v ↦ g(c + v) - g(c)` is conjugate to a basic germ near `0` in the partial quadrant `{r ≥ 0}`; `c` is the centre in the coordinates by sections. -/
theorem IsFilledSection.isScFredholmGermTame_model (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀)
    (hg : IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) (o₀ : X.O) :
    (D.model.bundle o₀).IsScFredholmGermTame (D.model.sec D.model_sec) (ULift.up ⟨X.center, X.center_mem⟩) := by
  have hfc : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hf.smooth hf.cen_mem
  obtain ⟨η, hη, hη'⟩ : ∃ η : ((mapBundle 𝒜 h).sp 2 le_rfl) 1, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 η = f (kcen X 𝒜 h) ∧ (η : ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).shift.smooth := by
    obtain ⟨η, hη⟩ := (ScScale.mem_smooth_iff _).1 hfc 1
    refine ⟨η, hη, (ScScale.mem_smooth_iff _).2 fun m => ?_⟩
    obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hfc (m + 1)
    refine ⟨y, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase_injective 1 ?_⟩
    rw [hη, ← hy]; exact (((mapBundle 𝒜 h).sp 2 le_rfl).shift_toBase m y).symm
  have hr := (GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW₀).1
  refine hf.isScFredholmGermTame_model_of_scPlus G hW₀ hcW₀ (isScSmooth_const_of_mem_smooth hr.isScDomain hη') hη ?_ o₀
  rw [(G.tgt_kcen 0 _).2, ← hη] at hg
  exact hg

end Filler
end SFT
