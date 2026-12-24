import GWMemoir.General.CompactnessContraction
import GWMemoir.General.DomainCompactnessTheorem
import GWMemoir.General.GhostType
import GWMemoir.General.StabilizationMapGerm
import GWMemoir.General.StableCurvesType

/-!
# The space of stable noded Riemann surfaces of a given type is compact

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.2 (Deligne–Mumford): the space of
isomorphism classes of stable noded Riemann surfaces of arithmetic genus `g` with `m` marked points is a compact
Hausdorff space.  Hausdorff and second countable is `StableCurvesTopology`; here is the compactness.

Let `Y_n` be stable noded surfaces of genus `g` with `M` ordered marked points.

1. The numbers of the components and of the nodal pairs of the `Y_n` are bounded (`card_components_le`,
   `ncard_nodes_le`), so a subsequence consists of surfaces `(S_{c_n}, k_n)` glued from one noded surface `S`, with
   `c_n → 0` and `k_n → j` (`domainCompactness`).
2. The unstable components of `S` are contracted (`contractsConstantComponents`, for the maps to a point): `S` can be
   chosen without unstable components.
3. Then `S` with its marked points is stable, and by Theorem 2.19 the surfaces glued from `S` with small parameters are
   members `α_{μ(t)}` of a uniformizing family of `S`, with `μ` continuous; so their classes converge to the class of `S`.

So `M̄_{g,m}` is sequentially compact, and it is second countable.

## Main results

* **`exists_gluedSeq_of_stable`**: a sequence of noded surfaces of genus `g` without unstable components has a subsequence
  glued from a noded surface without unstable components.
* `MarkedSurface.tendsto_mk_of_glue`: glued surfaces converge to the surface from which they are glued.
* **`isCompact_typeSet_moduli`**: the set of the classes of a given type is compact, for finitely many labels.
* **`compactSpace_moduliBar`**, `t2Space_moduliBar`, `secondCountable_moduliBar`: `M̄_{g,m}` is a compact Hausdorff space
  with a countable basis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

/-! ## 1. Maps to a point -/

/-- The point, as a manifold of dimension zero. -/
abbrev PointTarget : Type := EuclideanSpace ℝ (Fin 0)

/-- The symplectic form of a point. -/
def pointForm : SymplecticForm PointTarget PointTarget where
  form _ := 0
  antisymm _ _ _ := by simp
  nondeg _ _ _ := Subsingleton.elim _ _
  smooth _ := contDiff_of_subsingleton.contDiffOn
  closed _ _ _ a b c := by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Subsingleton.elim c 0]; simp

/-- The complex structure of a point. -/
def pointJ : AlmostComplexStructure PointTarget PointTarget where
  J _ := 0
  sq _ := Subsingleton.elim _ _
  smooth x₀ := by
    rw [show inTangentCoordinates 𝓘(ℝ, PointTarget) 𝓘(ℝ, PointTarget) id id
      (fun _ : PointTarget => (0 : PointTarget →L[ℝ] PointTarget)) x₀ = fun _ => 0 from
        funext fun _ => Subsingleton.elim _ _]
    exact contMDiffAt_const

lemma isCompatible_point : IsCompatible pointForm pointJ :=
  ⟨fun _ v w => by rw [Subsingleton.elim v 0, Subsingleton.elim w 0]; simp,
    fun _ v hv => (hv (Subsingleton.elim v 0)).elim⟩

lemma isJHol_point (u : ℂ → PointTarget) (O : Set ℂ) : IsJHol pointJ u O where
  smooth := by rw [show u = fun _ => 0 from Subsingleton.elim _ _]; exact contMDiffOn_const
  holo _ _ := Subsingleton.elim _ _

lemma energy_point (u : ℂ → PointTarget) (A : Set ℂ) : energy pointForm pointJ u A = 0 := by
  have h : ∀ z, energyDensity pointForm pointJ u z = 0 := fun z => by
    simp [energyDensity, sqNorm, pointForm]
  simp [energy, h]

variable {M : ℕ}

lemma isHolSeq_point {Y : ℕ → NodalSurface M} : IsHolSeq pointForm pointJ (Y := Y) (fun _ _ => 0) 0 where
  ne_top := ENNReal.zero_ne_top
  hol _ _ _ := isJHol_point _ _
  energy_le _ _ _ := (energy_point _ _).le
  matching _ _ := rfl

lemma bubbleLimit_point {Y : ℕ → NodalSurface M} (D : GluedSeq Y) :
    BubbleLimit pointForm pointJ (fun _ _ => 0) D fun _ => 0 where
  hol _ _ := isJHol_point _ _
  conv p _ := by
    refine ⟨continuousAt_const, ?_, ?_⟩
    · rw [show (fun q : ℕ × D.X.S => D.pull (fun _ _ => (0 : PointTarget)) q.1 q.2) = fun _ => 0 from
        Subsingleton.elim _ _]
      exact tendsto_const_nhds
    · refine (PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_const (c := (0 : PointTarget)))).congr
        (Eventually.of_forall fun _ => Subsingleton.elim _ _) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  neck y := by
    refine ⟨fun _ _ c hc => absurd hc not_lt_zero, fun c hc => ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩⟩
    exact (energy_point _ _).trans_lt hc

/-! ## 2. The subsequence -/

/-- The number of the components of a noded surface without unstable components. -/
theorem card_components_le_of_stable {X : NodalSurface M} (h : ∀ x, ¬ X.IsUnstableComponent x) :
    (Nat.card (ConnectedComponents X.S) : ℤ) ≤ |2 * X.arithGenus - 2 + M| + 1 := by
  have : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
  have h1 : smallSpheres X = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨h2, h3⟩ := mem_smallSpheres.1 hC
    exact h _ (Or.inl ⟨simplyConnected_of_genusOf_eq_zero h2, h3⟩)
  have h2 := card_components_le (X := X)
  rw [h1, Finset.card_empty] at h2
  rw [Nat.card_eq_fintype_card]
  simpa using h2

/-- **The subsequence.**  A sequence of noded surfaces of arithmetic genus `g` without unstable components has a
subsequence which consists of surfaces glued from one noded surface without unstable components. -/
theorem exists_gluedSeq_of_stable {g : ℤ} (Y : ℕ → NodalSurface M) (hg : ∀ n, (Y n).arithGenus = g)
    (hY : ∀ n x, ¬ (Y n).IsUnstableComponent x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : GluedSeq fun n => Y (φ n), ∀ x, ¬ D.X.IsUnstableComponent x := by
  have k1 : ∀ n, (Nat.card (ConnectedComponents (Y n).S) : ℤ) ≤ |2 * g - 2 + M| + 1 := fun n =>
    hg n ▸ card_components_le_of_stable (hY n)
  have k2 : ∀ n, ((Y n).nodes.ncard : ℤ) ≤ g - 1 + Nat.card (ConnectedComponents (Y n).S) := fun n => by
    have : Fintype (ConnectedComponents (Y n).S) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hg n]; exact ncard_nodes_le
  have k3 := le_abs_self g
  have k4 := abs_nonneg g
  have k5 := abs_nonneg (2 * g - 2 + M)
  obtain ⟨φ, hφ, ⟨D⟩⟩ := domainCompactness M (|2 * g - 2 + M| + 1 + |g|).toNat Y
    (fun n => by have := k1 n; omega) (fun n => by have := k1 n; have := k2 n; omega)
    (fun n => by rw [hg n]; omega)
  obtain ⟨ψ, hψ, D', V', -, h⟩ := contractsConstantComponents (m := M) isCompatible_point D (fun _ => 0) isHolSeq_point
    (fun n x hx => (hY _ x hx).elim) (bubbleLimit_point D)
  refine ⟨φ ∘ ψ, hφ.comp hψ, D', fun x hx => ?_⟩
  obtain ⟨y, -, hy⟩ := h x hx
  exact hy (Subsingleton.elim _ _)

/-! ## 3. The convergence of the classes -/

section Convergence

variable {L : Type} {β : MarkedSurface L} {𝒟 : SmallDiskStructure β.X}

/-- **Glued surfaces converge to the surface from which they are glued**: if `c_n → 0` and `k_n → j`, then the classes of
the surfaces `(S_{c_n}, k_n, M, D)` converge to the class of `(S, j, M, D)`. -/
theorem MarkedSurface.tendsto_mk_of_glue (hβ : β.Admissible) (hst : β.IsStable) (hoff : Disjoint 𝒟.union β.marks)
    {c : ℕ → PlumbingPar β.X} {k : ℕ → AlmostComplexStructure E2 β.X.S} (hk : ∀ n, 𝒟.AgreesOn (k n))
    (hc : ∀ x, Tendsto (fun n => (c n).at' x) atTop (𝓝 0)) (hkt : Tendsto k atTop (𝓝 β.X.j))
    {α : ℕ → MarkedSurface L} (hα : ∀ n, (α n).Admissible) (hstα : ∀ n, (α n).IsStable)
    (Φ : ∀ n, MarkedSurface.Iso (α n) (β.glue 𝒟 (c n) (k n) (hk n))) :
    Tendsto (fun n => Moduli.mk (α n) (hα n) (hstα n)) atTop (𝓝 (Moduli.mk β hβ hst)) := by
  classical
  obtain ⟨F, hF⟩ := hasUniversalFamilies L .logarithmic β hβ hst
  have h := hF.toIsUniformizing
  have : Finite β.marks := hβ.finite
  -- the gluing parameters for the logarithmic profile
  let b : ℕ → GluingPar β.X := fun n => if hn : ∀ p, ‖(c n).1 p‖ < 1 / 2 then ⟨(c n).1, hn⟩ else 0
  have hc' : ∀ p, Tendsto (fun n => (c n).1 p) atTop (𝓝 0) := fun p => by
    obtain ⟨x, hx⟩ := exists_nodeOf p
    have := hc x
    rw [← hx]; exact this
  have hsm : ∀ᶠ n in atTop, ∀ p, ‖(c n).1 p‖ < 1 / 2 := by
    have : Finite β.X.nodes := β.X.finite_nodes
    refine eventually_all.2 fun p => ?_
    have h1 := (hc' p).norm
    rw [norm_zero] at h1
    exact h1.eventually (gt_mem_nhds (by norm_num))
  have hb : Tendsto b atTop (𝓝 0) := by
    refine Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 ?_
    refine (tendsto_pi_nhds.2 hc' : Tendsto (fun n => (c n).1) atTop (𝓝 0)).congr' ?_
    filter_upwards [hsm] with n hn
    exact (congrArg Subtype.val (dif_pos hn : b n = ⟨(c n).1, hn⟩)).symm
  -- the classifying map
  let k₀ : {k : AlmostComplexStructure E2 β.X.S // 𝒟.AgreesOn k} := ⟨β.X.j, fun _ _ _ => rfl⟩
  let t : ℕ → DomainPar 𝒟 β.marks := fun n => basePar β 𝒟 (b n) ⟨k n, hk n⟩
  have hk' : Tendsto (fun n => (⟨k n, hk n⟩ : {k : AlmostComplexStructure E2 β.X.S // 𝒟.AgreesOn k})) atTop (𝓝 k₀) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 hkt
  have ht : Tendsto t atTop (𝓝 (basePar β 𝒟 0 k₀)) :=
    ((continuous_basePar β 𝒟).tendsto (0, k₀)).comp (hb.prodMk_nhds hk')
  have hsh : IsShort twoScale (GluingProfile.logarithmic.par (basePar β 𝒟 0 k₀).1) := by
    intro x
    change twoScale.1 ^ 2 * ‖(GluingProfile.logarithmic.par (0 : GluingPar β.X)).at' x‖ < 1
    rw [GluingProfile.par_zero]
    change twoScale.1 ^ 2 * ‖(0 : ℂ)‖ < 1
    rw [norm_zero, mul_zero]; exact zero_lt_one
  obtain ⟨ψ⟩ := exists_domSurfZero (κ := .logarithmic) hβ 𝒟
  obtain ⟨μ, f, h1, -, h3⟩ := hF.universal β.X 𝒟 β.marks (markLabel β) (basePar β 𝒟 0 k₀)
    (goodPoints_basePar hβ hoff 0 k₀) hsh 0 (ψ.trans (F.isoZero .logarithmic))
  have h4 : Tendsto (fun n => F.cls .logarithmic h.adm h.stable (μ (t n))) atTop (𝓝 (Moduli.mk β hβ hst)) := by
    have h5 := (h.continuous.tendsto _).comp (h3.self_of_nhds.continuousAt.tendsto.comp ht)
    rw [h1, h.cls_zero] at h5
    exact h5
  refine h4.congr' ?_
  filter_upwards [ht.eventually h3, hsm] with n hn hn'
  obtain ⟨χ, -⟩ := hn.iso
  have e : GluingProfile.logarithmic.par (b n) = c n := Subtype.ext (by
    have e₁ : b n = ⟨(c n).1, hn'⟩ := dif_pos hn'
    change (b n).1 = _
    rw [e₁])
  have e' : Nonempty (MarkedSurface.Iso (β.glue 𝒟 (GluingProfile.logarithmic.par (b n)) (k n) (hk n)) (α n)) := by
    rw [e]; exact ⟨(Φ n).symm⟩
  exact Moduli.mk_eq_iff.2 ⟨(χ.symm.trans (baseParIso hβ 𝒟 (b n) ⟨k n, hk n⟩)).trans e'.some⟩

end Convergence

/-! ## 4. Compactness -/

section Compact

variable {L : Type}

/-- The marked points of a surface, in an order given by the labels. -/
lemma exists_ordered_marks [Finite L] (m : L → ℕ) : ∃ (M : ℕ) (ℓ : Fin M → L), ∀ α : MarkedSurface L, α.Admissible →
    (∀ l, (α.P l).ncard = m l) → ∃ z : Fin M → α.X.S, Injective z ∧ ∀ l, z '' {i | ℓ i = l} = α.P l := by
  let e : Fin (Nat.card (Σ l, Fin (m l))) ≃ Σ l, Fin (m l) := (Finite.equivFin _).symm
  refine ⟨_, fun i => (e i).1, fun α hα hm => ?_⟩
  have hf : ∀ l, Finite (α.P l) := fun l => hα.finite.subset (subset_iUnion α.P l)
  have hc : ∀ l, Nonempty (Fin (m l) ≃ α.P l) := fun l => by
    have h1 : Nat.card (α.P l) = m l := hm l
    exact ⟨h1 ▸ (Finite.equivFin (α.P l)).symm⟩
  let w : ∀ s : Σ l, Fin (m l), α.X.S := fun s => ((hc s.1).some s.2).1
  have hw : Injective w := by
    rintro ⟨l, a⟩ ⟨l', a'⟩ h
    obtain rfl : l = l' := by
      by_contra hne
      exact disjoint_left.1 (hα.disjoint l l' hne) ((hc l).some a).2
        (by have h' : ((hc l).some a).1 = ((hc l').some a').1 := h
            rw [h']; exact ((hc l').some a').2)
    have : a = a' := (hc l).some.injective (Subtype.ext h)
    rw [this]
  refine ⟨fun i => w (e i), hw.comp e.injective, fun l => ?_⟩
  ext p
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact ((hc _).some _).2
  · intro hp
    refine ⟨e.symm ⟨l, (hc l).some.symm ⟨p, hp⟩⟩, ?_, ?_⟩
    · change (e (e.symm _)).1 = l
      rw [e.apply_symm_apply]
    · change w (e (e.symm _)) = p
      rw [e.apply_symm_apply]
      change ((hc l).some ((hc l).some.symm ⟨p, hp⟩)).1 = p
      rw [Equiv.apply_symm_apply]

/-- **The set of the classes of a given type is sequentially compact.** -/
theorem isSeqCompact_typeSet_moduli [Finite L] (g : ℤ) (m : L → ℕ) : IsSeqCompact (typeSet (L := L) g m) := by
  intro x hx
  choose α hα hst hxα hg hm using hx
  obtain ⟨M, ℓ, hz⟩ := exists_ordered_marks (L := L) m
  choose z hzi hzP using fun n => hz (α n) (hα n) (hm n)
  have hr : ∀ n, range (z n) = (α n).marks := fun n => by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact mem_iUnion.2 ⟨ℓ i, by rw [← hzP]; exact ⟨i, rfl, rfl⟩⟩
    · intro hp
      obtain ⟨l, hl⟩ := mem_iUnion.1 hp
      rw [← hzP] at hl
      obtain ⟨i, -, rfl⟩ := hl
      exact ⟨i, rfl⟩
  have hzn : ∀ n, ∀ i, ∀ p ∈ (α n).X.nodes, z n i ∉ p := fun n i p hp h =>
    disjoint_left.1 (hα n).off_nodes (hr n ▸ mem_range_self i) ⟨p, hp, h⟩
  let Y : ℕ → NodalSurface M := fun n => (α n).X.setMarked (z n) (hzi n) (hzn n)
  have hY : ∀ n x, ¬ (Y n).IsUnstableComponent x := fun n y hy => by
    have h1 : IsUnstableOn (α n).X (range (z n)) (connectedComponent y) := hy
    rw [hr n] at h1
    exact hasStableComponents_of_isStable (hα n) (hst n) y h1
  obtain ⟨φ, hφ, D, hD⟩ := exists_gluedSeq_of_stable Y hg hY
  -- the limit
  have hoff0 : ∀ i : Fin 0, (i.elim0 : D.X.S) ∉ D.𝒟.union := fun i => i.elim0
  let β : MarkedSurface L := ⟨D.X.unmarked, fun l => D.X.marked '' {i | ℓ i = l}⟩
  let 𝒟 : SmallDiskStructure β.X := D.𝒟.withMarks Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have hβm : β.marks = range D.X.marked := by
    ext p
    constructor
    · intro hp
      obtain ⟨l, i, -, rfl⟩ := mem_iUnion.1 hp
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact mem_iUnion.2 ⟨ℓ i, i, rfl, rfl⟩
  have hβ : β.Admissible := by
    refine ⟨hβm ▸ finite_range _, fun l l' hl => disjoint_left.2 ?_, hβm ▸ disjoint_left.2 ?_⟩
    · rintro _ ⟨i, hi, rfl⟩ ⟨i', hi', h⟩
      rw [D.X.marked.injective h] at hi'
      exact hl (hi.symm.trans hi')
    · rintro _ ⟨i, rfl⟩ ⟨p, hp, h⟩; exact D.X.marked_not_nodal i p hp h
  have hstβ : β.IsStable := MarkedSurface.isStable_of_components hβ fun y hy => hD y (by
    have h1 : IsUnstableOn D.X β.marks (connectedComponent y) := hy
    rw [hβm] at h1; exact h1)
  have hoff : Disjoint 𝒟.union β.marks := disjoint_right.2 fun p hp h => by
    rw [hβm] at hp
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 h
    refine D.𝒟.marked y i ?_
    have e := SmallDiskStructure.cdisk_eq_image (𝒟 := D.𝒟) (x := y) (r := 1) le_rfl
    exact e ▸ hy
  let Φ : ∀ n, MarkedSurface.Iso (α (φ n)) (β.glue 𝒟 (D.c n) (D.k n) (D.agrees n)) := fun n =>
    MarkedSurface.Iso.symm ⟨⟨(D.iso n).φ, (D.iso n).holo, fun i => i.elim0, (D.iso n).nodes⟩, fun l => by
      change (D.iso n).φ '' (D.𝒟.proj (D.c n) '' (D.X.marked '' {i | ℓ i = l})) = (α (φ n)).P l
      rw [← hzP, image_image, image_image]
      exact image_congr fun i _ => (D.iso n).marked i⟩
  have key := MarkedSurface.tendsto_mk_of_glue hβ hstβ hoff D.agrees D.c_lim D.k_lim (fun n => hα (φ n))
    (fun n => hst (φ n)) Φ
  have key' : Tendsto (x ∘ φ) atTop (𝓝 (Moduli.mk β hβ hstβ)) :=
    key.congr fun n => (hxα (φ n)).symm
  exact ⟨_, (isClosed_typeSet_moduli g m).mem_of_tendsto key' (Eventually.of_forall fun n =>
    ⟨α (φ n), hα _, hst _, hxα _, hg _, hm _⟩), φ, hφ, key'⟩

/-- **Theorem 2.2, compactness**: the space of the classes of stable noded Riemann surfaces of arithmetic genus `g` with
`m(l)` marked points with the label `l` is compact. -/
theorem isCompact_typeSet_moduli [Finite L] (g : ℤ) (m : L → ℕ) : IsCompact (typeSet (L := L) g m) := by
  have := secondCountable_moduli L
  exact (isSeqCompact_typeSet_moduli g m).isCountablyCompact.isCompact

end Compact

/-! ## 5. The space `M̄_{g,m}` -/

/-- **`M̄_{g,m}` is compact.** -/
theorem compactSpace_moduliBar (g : ℤ) (m : ℕ) : CompactSpace (ModuliBar g m) :=
  isCompact_iff_compactSpace.1 (isCompact_typeSet_moduli _ _)

/-- `M̄_{g,m}` is a Hausdorff space. -/
theorem t2Space_moduliBar (g : ℤ) (m : ℕ) : T2Space (ModuliBar g m) :=
  have := t2Space_moduli (Fin m)
  inferInstanceAs (T2Space (Subtype _))

/-- `M̄_{g,m}` has a countable basis. -/
theorem secondCountable_moduliBar (g : ℤ) (m : ℕ) : SecondCountableTopology (ModuliBar g m) :=
  have := secondCountable_moduli (Fin m)
  inferInstanceAs (SecondCountableTopology (Subtype _))

end GWMemoir.General
