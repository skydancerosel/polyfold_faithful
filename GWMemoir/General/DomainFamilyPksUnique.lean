import GWMemoir.General.DomainFamilyUniversal
import GWMemoir.General.DomainFamilyComparison
import GWMemoir.General.DomainFamilyLocalUniversal

/-!
# The partial Kodaira differential and Theorem 2.19

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20 and 26–28.

The definition of the partial Kodaira differential uses a family of structures on `α_{o₀}` which is obtained by freezing
the gluing parameters.  Two such families differ by isomorphisms `g_w` with `g_0 = id` which leave the special points in place,
so the classes of their derivatives in `H¹(α_{o₀})` agree.  Therefore every good uniformizing family has the
local universal property at each of its points, and hence the universal property.

## Main results

* `contMDiffAt_of_coreSmoothAt_const`: core-smooth families of maps of one surface are smooth off the nodal points.
* **`FrozenFamily.bijective_pks_iff`**: the bijectivity of the partial Kodaira differential does not depend on the
  frozen family.
* `localUniversal_of_frozenFamily`: the local universal property from one bijective partial Kodaira differential.
* **`theorem_2_19`**: Theorem 2.19 for the exponential gluing profile.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

/-- A core-smooth family of maps from a fixed glued surface to a fixed glued surface is smooth in the parameter and the
point, at the points which are not nodal. -/
theorem contMDiffAt_of_coreSmoothAt_const {m m' : ℕ} {X : NodalSurface m} {Y : NodalSurface m'}
    {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {T W : Type} [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W} {c : PlumbingPar X} {c' : PlumbingPar Y}
    {f : T → 𝒟.Glued c → 𝒟'.Glued c'} {t₀ : T} (h : CoreSmoothAt 𝒟 𝒟' θ (fun _ => c) (fun _ => c') f t₀)
    {g : W → 𝒟.Glued c → 𝒟'.Glued c'} (hθ : ∀ s ∈ 𝓝 t₀, θ '' s ∈ 𝓝 (θ t₀)) (hg : ∀ t ζ, g (θ t) ζ = f t ζ)
    {p : X.S} (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × 𝒟.Glued c => g z.1 z.2) (θ t₀, 𝒟.proj c p) := by
  obtain ⟨F, hF, -, he⟩ := h p hp hn
  have h1 : F (θ t₀, p) ∈ 𝒟'.dom c' := he.self_of_nhds.1
  -- the local inverse of the projection
  set σ := (GluingRel.loc (G := 𝒟.plumb c) hp).symm with hσ
  have hσ0 : σ (𝒟.proj c p) = p := GluingRel.loc_symm_proj (G := 𝒟.plumb c) hp
  have hσs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ σ (𝒟.proj c p) := GluingRel.contMDiffAt_loc_symm (G := 𝒟.plumb c) hp
  have hσe : ∀ᶠ ζ in 𝓝 (𝒟.proj c p), 𝒟.proj c (σ ζ) = ζ := by
    filter_upwards [(GluingRel.loc (G := 𝒟.plumb c) hp).open_target.mem_nhds
      ((GluingRel.loc (G := 𝒟.plumb c) hp).map_source (GluingRel.mem_loc_source hp))] with ζ hζ
      using GluingRel.proj_loc_symm hp hζ
  have h2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
      (fun z : W × 𝒟.Glued c => (z.1, σ z.2)) (θ t₀, 𝒟.proj c p) :=
    contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (θ t₀, 𝒟.proj c p) (g := σ)
      (f := fun z : W × 𝒟.Glued c => z.2) hσs contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun z : W × 𝒟.Glued c => 𝒟'.proj c' (F (z.1, σ z.2))) (θ t₀, 𝒟.proj c p) := by
    have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (𝒟'.proj c') (F (θ t₀, σ (𝒟.proj c p))) := by
      rw [hσ0]; exact GluingRel.contMDiffAt_proj (G := 𝒟'.plumb c') h1
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (θ t₀, 𝒟.proj c p) (g := 𝒟'.proj c')
      (f := fun z : W × 𝒟.Glued c => F (z.1, σ z.2)) h4 ?_
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ t₀, 𝒟.proj c p) (g := F) (by
      rw [hσ0]; exact hF) h2
  refine h3.congr_of_eventuallyEq ?_
  -- the parameters `θ(t)` fill a neighbourhood
  have h5 : ∀ᶠ z in 𝓝 (θ t₀, p), 𝒟'.proj c' (F z) = g z.1 (𝒟.proj c z.2) := by
    rw [nhds_prod_eq] at he
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 he
    filter_upwards [prod_mem_nhds (hθ U hU) hV] with z hz
    obtain ⟨⟨t, ht, ht'⟩, hz2⟩ := hz
    have h6 := (hUV (show ((t, z.2) : T × X.S) ∈ U ×ˢ V from ⟨ht, hz2⟩)).2
    have h7 : z = (θ t, z.2) := Prod.ext ht'.symm rfl
    rw [h7, hg]; exact h6
  have h6 : ContinuousAt (fun z : W × 𝒟.Glued c => (z.1, σ z.2)) (θ t₀, 𝒟.proj c p) := h2.continuousAt
  rw [ContinuousAt, hσ0] at h6
  filter_upwards [h6.eventually h5, continuousAt_snd.eventually hσe] with z a1 a2
  rw [a1, a2]

namespace LocalFamily

variable {L : Type} {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α} {o₀ : F.O}

/-- The parameters of a frozen family fill a neighbourhood of `0`. -/
lemma image_val_mem_nhds (s : Set (F.FrozenPar o₀)) (hs : s ∈ 𝓝 (F.frozenZero o₀)) :
    Subtype.val '' s ∈ 𝓝 (0 : F.Npar o₀ × F.𝔡.E) := by
  have h1 : IsOpen {w : F.Npar o₀ × F.𝔡.E | ((o₀.1.1 + w.1.1, o₀.1.2 + w.2) : F.Param) ∈ F.O} :=
    F.isOpen_O.preimage (contDiff_addPar o₀).continuous
  exact (h1.isOpenEmbedding_subtypeVal.image_mem_nhds (x := F.frozenZero o₀)).2 hs

/-- **The bijectivity of the partial Kodaira differential does not depend on the frozen family.** -/
theorem FrozenFamily.bijective_pks_iff (hα : α.Admissible) (S S' : F.FrozenFamily κ o₀) :
    Bijective S.pks ↔ Bijective S'.pks := by
  classical
  have hadm := F.admissible hα κ o₀
  have hZ : (F.surf κ o₀).Z.Finite := hadm.finite.union (finite_nodalPts _)
  have hne : Nonempty (F.𝒟.Glued (F.c κ o₀)) := glued_nonempty F.𝒟 (F.c κ o₀)
  -- the maps `g_w = (f'_w)⁻¹ ∘ f_w`
  let inv' : ∀ t : F.FrozenPar o₀, F.𝒟.Glued (F.c κ (shift t)) → F.𝒟.Glued (F.c κ o₀) := fun t => invFun (S'.f t)
  let G : F.FrozenPar o₀ → F.𝒟.Glued (F.c κ o₀) → F.𝒟.Glued (F.c κ o₀) := fun t ζ => inv' t (S.f t ζ)
  let g : F.Npar o₀ × F.𝔡.E → (F.surf κ o₀).X.S → (F.surf κ o₀).X.S := fun w ζ =>
    if h : ((o₀.1.1 + w.1.1, o₀.1.2 + w.2) : F.Param) ∈ F.O then G ⟨w, h⟩ ζ else ζ
  have hgG : ∀ (t : F.FrozenPar o₀) ζ, g t.1 ζ = G t ζ := fun t ζ => dif_pos t.2
  have hinv : ∀ᶠ t in 𝓝 (F.frozenZero o₀), ∀ ζ, inv' t (S'.f t ζ) = ζ := by
    filter_upwards [S'.iso] with t ht ζ
    obtain ⟨φ, hφ⟩ := ht
    exact leftInverse_invFun (fun a b hab => φ.φ.injective ((hφ a).trans (hab.trans (hφ b).symm))) ζ
  have hisoG : ∀ᶠ t in 𝓝 (F.frozenZero o₀), ∃ Φ : (withJ (F.surf κ o₀).X (S.k t.1)).Iso
      (withJ (F.surf κ o₀).X (S'.k t.1)), ∀ p, Φ.φ p = G t p := by
    filter_upwards [S.iso, S'.iso, hinv] with t ⟨φ, hφ⟩ ⟨φ', hφ'⟩ h1
    refine ⟨(φ.trans φ'.symm).1, fun p => ?_⟩
    change φ'.symm.φ (φ.φ p) = inv' t (S.f t p)
    exact (h1 (φ'.symm.φ (φ.φ p))).symm.trans
      (congrArg (inv' t) (((hφ' _).symm.trans (φ'.apply_symm_apply _)).trans (hφ p)))
  have hval : ∀ {P : F.FrozenPar o₀ → Prop}, (∀ᶠ t in 𝓝 (F.frozenZero o₀), P t) →
      ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ t : F.FrozenPar o₀, t.1 = w ∧ P t := fun h => by
    filter_upwards [image_val_mem_nhds _ h] with w hw
    obtain ⟨t, h1, h2⟩ := hw; exact ⟨t, h2, h1⟩
  have hiso : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ Φ : (withJ (F.surf κ o₀).X (S.k w)).Iso
      (withJ (F.surf κ o₀).X (S'.k w)), ∀ p, Φ.φ p = g w p := by
    filter_upwards [hval hisoG] with w hw
    obtain ⟨t, rfl, Φ, hΦ⟩ := hw
    exact ⟨Φ, fun p => (hΦ p).trans (hgG t p).symm⟩
  have h0 : ∀ p, g 0 p = p := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) ζ
    refine (hgG (F.frozenZero o₀) _).trans ?_
    have h1 : S.f (F.frozenZero o₀) (F.𝒟.proj (F.c κ o₀) p) = S'.f (F.frozenZero o₀) (F.𝒟.proj (F.c κ o₀) p) :=
      (S.f_zero p hp).trans (S'.f_zero p hp).symm
    exact (congrArg (inv' _) h1).trans (hinv.self_of_nhds _)
  have hfix : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ z ∈ (F.surf κ o₀).Z, z ∉ nodalPts (F.surf κ o₀).X → g w z = z := by
    filter_upwards [hval hinv] with w hw z hz hzn
    obtain ⟨t, rfl, ht⟩ := hw
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hz.resolve_right hzn)
    obtain ⟨p, hp, rfl⟩ := hl
    have hoff : ∀ x, p ∉ F.𝒟.cdisk x 1 := fun x hx =>
      disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) (mem_iUnion_of_mem l hp)
    refine (hgG t _).trans ?_
    exact (congrArg (inv' t) ((S.core t p hoff).trans (S'.core t p hoff).symm)).trans (ht _)
  -- smoothness off the nodal points
  have hθ : ContinuousAt (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (F.frozenZero o₀) :=
    continuous_subtype_val.continuousAt
  have hcs' : CoreSmoothAt F.𝒟 F.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun t => F.c κ (shift t))
      (fun _ => F.c κ o₀) inv' (F.frozenZero o₀) := by
    obtain ⟨φ, hφ⟩ := S'.iso.self_of_nhds
    refine CoreSmoothAt.inv S'.coreSmooth hθ continuousAt_const ?_ φ.φ (fun ζ => (hφ ζ).symm) (fun p hp hn => ?_) hinv
    · have h1 : SmoothGluingPar (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun t => F.a (shift t))
          (F.frozenZero o₀) := ⟨fun w => (addPar o₀ w).1, (contDiff_fst.comp (contDiff_addPar o₀)).contDiffAt,
        Eventually.of_forall fun _ => rfl⟩
      exact h1.par κ
    · refine ⟨p, ?_, hn, (S'.f_zero p hp).symm⟩
      rw [shift_zero]; exact hp
  have hcs := hcs'.comp' S.coreSmooth hθ
  have hoffn : ∀ p ∉ nodalPts (F.surf κ o₀).X, ContMDiffAt (𝓘(ℝ, F.Npar o₀ × F.𝔡.E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun z : (F.Npar o₀ × F.𝔡.E) × (F.surf κ o₀).X.S => g z.1 z.2) (0, p) := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) ζ
    refine contMDiffAt_of_coreSmoothAt_const (t₀ := F.frozenZero o₀) (g := g) hcs
      (fun s hs => image_val_mem_nhds s hs) hgG hp fun hn => hζ ?_
    exact (SmallDiskStructure.mem_nodalPts_glueC (F.agreesOn o₀)).2
      ⟨⟨p, hn⟩, (SmallDiskStructure.nodal_mem_dom_iff (𝒟 := F.𝒟) ⟨p, hn⟩).1 hp, rfl⟩
  exact ks_eq_of_isomorphisms hZ S.smooth S'.smooth (S.k_zero.trans S'.k_zero.symm) hiso h0 hfix hoffn

/-- **The local universal property from one bijective partial Kodaira differential.** -/
theorem localUniversal_of_frozenFamily (hs : F.Short κ) (hα : α.Admissible) (hst : (F.surf κ o₀).IsStable)
    (S : F.FrozenFamily κ o₀) (hS : Bijective S.pks) : LocalUniversal κ F o₀ :=
  localUniversal_of_bijective hs o₀ hα hst ((S.bijective_pks_iff hα _).1 hS)

/-- The condition on the constants holds for the exponential profile. -/
lemma short_exponential (F : LocalFamily α) : F.Short .exponential := fun o => isShort_exponential (F.a o)

end LocalFamily

/-- **Memoir Theorem 2.19** for the exponential gluing profile: every good uniformizing family has the universal
property. -/
theorem theorem_2_19 (L : Type) : Theorem_2_19 L .exponential := fun _ F h =>
  universalProperty_of_local fun o => by
    obtain ⟨S, hS, -⟩ := h.kodaira o
    exact localUniversal_of_frozenFamily (short_exponential F) h.adm (h.stable o) S hS

end GWMemoir.General
