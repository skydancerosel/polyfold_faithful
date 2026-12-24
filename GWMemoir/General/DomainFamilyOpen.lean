import GWMemoir.General.DomainFamilyPksUnique
import GWMemoir.General.DeligneMumfordTopology

/-!
# The map `p` of a local family is open; the universal property of short families

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.12, Theorem 2.13 and Theorem 2.19, pp. 18–28.

If the family `o ↦ α_o` has the local universal property at `o₀`, then the surfaces `(Y_a, k)` glued from `Y = α_{o₀}`,
with `|a|` small and `k` close to the structure of `Y`, are isomorphic to members `α_{μ(k, a)}` with `μ` continuous and
`μ(j, 0) = o₀`.  So the image under `p` of a neighbourhood of `o₀` contains a set `V(Y, U, D, ε)`.

For the logarithmic profile the plumbing constant is the gluing parameter itself.  The universal property is stated for
the families, and at the parameters, for which these constants are smaller than `1/4`; for the exponential profile this
is no condition.

## Main results

* `basicSet_mono`, `exists_basicSet_exponential_subset`: the sets `V(α, U, D, ε)` for the two profiles.
* **`LocalFamily.isOpenMap_cls`**: the map `p(o) = [α_o]` is open.
* `ShortUniversalProperty`, **`shortUniversalProperty_of_isUniformizing`**: Theorem 2.19 for short families, for both
  profiles.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

variable {L : Type} {κ : GluingProfile} {α : MarkedSurface L}

/-! ## 1. The two profiles -/

lemma basicSet_mono (𝒟 : SmallDiskStructure α.X) (U : Set (AlmostComplexStructure E2 α.X.S)) {ε ε' : ℝ}
    (h : ε ≤ ε') : basicSet κ α 𝒟 U ε ⊆ basicSet κ α 𝒟 U ε' := by
  rintro q ⟨a, k, hk, h1, h2, h3, h4⟩
  exact ⟨a, k, hk, h1, h2, fun p => (h3 p).trans_le h, h4⟩

/-- A set `V(α, U, D, ε)` for the profile `κ` contains one for the exponential profile. -/
theorem exists_basicSet_exponential_subset (κ : GluingProfile) (𝒟 : SmallDiskStructure α.X)
    (U : Set (AlmostComplexStructure E2 α.X.S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 / 2 ∧ basicSet .exponential α 𝒟 U ε' ⊆ basicSet κ α 𝒟 U ε := by
  cases κ
  · exact ⟨min ε (1 / 4), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      basicSet_mono 𝒟 U (min_le_left _ _)⟩
  · have h1 : Tendsto (fun r : ℝ => ‖gluingConst r‖) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun r : ℝ => ‖gluingConst r‖ :=
        (contDiff_gluingConst.continuous.comp Complex.continuous_ofReal).norm
      have h3 := h2.tendsto 0
      rw [Complex.ofReal_zero, gluingConst_zero, norm_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
    obtain ⟨r, ⟨h5, h6⟩, h7⟩ := ((h1.eventually (gt_mem_nhds hε)).and h4 |>.and self_mem_nhdsWithin).exists
    refine ⟨r, h7, h6, ?_⟩
    rw [basicSet_exponential 𝒟 U h7 h6.le]
    exact basicSet_mono 𝒟 U h5.le

/-! ## 2. The map `p` is open -/

namespace LocalFamily

/-- **The map `p(o) = [α_o]` is open** if the family has the local universal property at every point. -/
theorem isOpenMap_cls (F : LocalFamily α) (hα : α.Admissible) (hst : ∀ o, (F.surf κ o).IsStable)
    (hL : ∀ o₀ : F.O, LocalUniversal κ F o₀) : IsOpenMap (F.cls κ hα hst) := by
  refine isOpenMap_iff_nhds_le.2 fun o₀ s hs => ?_
  have hadm := F.admissible hα κ o₀
  have hfin : ((F.surf κ o₀).Aut : Set ((F.surf κ o₀).X.Iso (F.surf κ o₀).X)).Finite := @toFinite _ _ (hst o₀)
  -- invariant discs of `Y = α_{o₀}` which avoid the marked points
  obtain ⟨𝒟, h1, h2⟩ := exists_smallDiskStructure_invariant (F.surf κ o₀).X ((F.surf κ o₀).Aut : Set _)
    hfin (F.surf κ o₀).Aut.one_mem (fun g hg h hh => (F.surf κ o₀).Aut.mul_mem hh hg)
    (fun g hg => (F.surf κ o₀).Aut.inv_mem hg) (N := fun _ => (F.surf κ o₀).marksᶜ) fun x =>
      hadm.finite.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hadm.off_nodes h x.2
  have hoff : Disjoint 𝒟.union (F.surf κ o₀).marks :=
    disjoint_left.2 fun p hp => SmallDiskStructure.union_subset h1 hp
  obtain ⟨μ, f, hμ0, -, hμ⟩ := hL o₀ 𝒟 hoff
  have hc : ContinuousAt μ (localBase 𝒟) := hμ.self_of_nhds.continuousAt
  have hP : ∀ᶠ t in 𝓝 (localBase 𝒟), F.cls κ hα hst (μ t) ∈ s ∧
      Nonempty (MarkedSurface.Iso ((F.surf κ o₀).glue 𝒟 (κ.par t.2) t.1.1 t.1.2) (F.surf κ (μ t))) := by
    refine (hc.eventually (by rw [hμ0]; exact hs)).and (hμ.mono fun t ht => ?_)
    exact ⟨ht.iso.choose⟩
  have hsw : Tendsto (Prod.swap : GluingPar (F.surf κ o₀).X × {k // 𝒟.AgreesOn k} → LocalPar 𝒟)
      (𝓝 (0, ⟨(F.surf κ o₀).X.j, fun _ _ _ => rfl⟩)) (𝓝 (localBase 𝒟)) := continuous_swap.tendsto _
  obtain ⟨U, ε, a1, a2, a3, a4, a5, a6⟩ := exists_box (hsw.eventually hP)
  obtain ⟨ε', b1, b2, b3⟩ := exists_basicSet_exponential_subset κ 𝒟 U a4
  have hV : IsOpen (basicSet .exponential (F.surf κ o₀) 𝒟 U ε') :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨_, 𝒟, U, ε', ⟨hadm, hst o₀, fun g => h2 g.1 g.2, hoff, a1, a2, a3, b1, b2⟩, rfl⟩
  refine mem_of_superset (hV.mem_nhds (mem_basicSet_self hadm (hst o₀) a2 b1)) fun q hq => ?_
  obtain ⟨a, k, hk, c1, c2, c3, c4, rfl⟩ := b3 hq
  obtain ⟨d1, ⟨φ⟩⟩ := a6 a k hk c3 c4
  have e : Moduli.mk _ c1 c2 = F.cls κ hα hst (μ (⟨k, hk⟩, a)) := Moduli.mk_eq_iff.2 ⟨φ⟩
  rw [e]; exact d1

end LocalFamily

/-! ## 3. The universal property of short families -/

/-- **The universal property at short parameters**: the property `UniversalProperty κ F` for the parameters
`t₀ = (b₀, k₀, σ₀)` whose plumbing constants are smaller than `1/4`. -/
def ShortUniversalProperty (κ : GluingProfile) (F : LocalFamily α) : Prop :=
  ∀ (X' : NodalSurface 0) (𝒟' : SmallDiskStructure X') (I : Type) [Finite I] (ℓ : I → L)
    (t₀ : DomainPar 𝒟' I), GoodPoints κ t₀ → IsShort twoScale (κ.par t₀.1) → ∀ (o₀ : F.O)
    (ψ : MarkedSurface.Iso (domSurf κ ℓ t₀) (F.surf κ o₀)),
    ∃ (μ : DomainPar 𝒟' I → F.O)
      (f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → F.𝒟.Glued (F.c κ (μ t))),
      μ t₀ = o₀ ∧
      (∀ ζ, ∀ q ∈ F.𝒟.dom (F.c κ o₀), ψ.φ ζ = F.𝒟.proj (F.c κ o₀) q →
        f t₀ ζ = F.𝒟.proj (F.c κ (μ t₀)) q) ∧
      ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt κ ℓ F μ f t

/-- A good uniformizing family whose plumbing constants are smaller than `1/4` has the local universal property at every
point. -/
theorem localUniversal_of_isUniformizing {F : LocalFamily α} (h : IsUniformizing κ F) (hs : F.Short κ) (o : F.O) :
    LocalUniversal κ F o := by
  obtain ⟨S, hS, -⟩ := h.kodaira o
  exact localUniversal_of_frozenFamily hs h.adm (h.stable o) S hS

/-- **Memoir Theorem 2.19 for short families**, for both gluing profiles. -/
theorem shortUniversalProperty_of_isUniformizing {F : LocalFamily α} (h : IsUniformizing κ F) (hs : F.Short κ) :
    ShortUniversalProperty κ F := fun _ _ _ _ _ _ hg ht o₀ ψ =>
  exists_germ_of_localUniversal (localUniversal_of_isUniformizing h hs o₀) hg ht ψ

end GWMemoir.General
