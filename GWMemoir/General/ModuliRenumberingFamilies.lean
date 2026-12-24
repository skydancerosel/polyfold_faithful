import GWMemoir.General.StabilizationPolyfoldMap

/-!
# The numbering of the marked points: universal families of stable surfaces

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1–2.2 (Theorem 2.2, Definition
2.12, Theorem 2.13), Theorem 1.12.

A permutation `σ` of the labels carries `(S, j, M, D)`, with the marked points `P_l`, to the same noded surface with the marked points
`P_{σ(l)}`.  The deformations, the small disk structures and the parameters of a uniformizing family do not change.

* `MarkedSurface.permuted`, `Iso.permuted`, `Iso.unpermuted`: the surfaces and their isomorphisms;
* **`permuteModuli`**, `continuous_permuteModuli`: the homeomorphism of the space of isomorphism classes;
* `LocalFamily.permuted`; **`IsUniformizing.permuted`**, **`IsUniversalFamily.permuted`**: the families;
* `IsTransition.permuted`: the transition germs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

variable {L : Type} (σ : Equiv.Perm L)

/-! ## 1. Surfaces and isomorphisms -/

namespace MarkedSurface

/-- **The surface with the marked points `P_{σ(l)}`.** -/
def permuted (α : MarkedSurface L) : MarkedSurface L := α.relabel fun l => α.P (σ l)

variable {α β γ : MarkedSurface L}

lemma marks_permuted (α : MarkedSurface L) : (α.permuted σ).marks = α.marks :=
  σ.surjective.iUnion_comp α.P

lemma permuted_symm (α : MarkedSurface L) : (α.permuted σ).permuted σ.symm = α := by
  obtain ⟨X, P⟩ := α
  exact congrArg (MarkedSurface.mk X) (funext fun l => congrArg P (σ.apply_symm_apply l))

lemma symm_permuted (α : MarkedSurface L) : (α.permuted σ.symm).permuted σ = α := permuted_symm σ.symm α

/-- An isomorphism preserves the marked points in the other numbering. -/
def Iso.permuted (f : Iso α β) : Iso (α.permuted σ) (β.permuted σ) := ⟨f.1, fun l => f.2 (σ l)⟩

/-- An isomorphism for the other numbering is one for the first. -/
def Iso.unpermuted (f : Iso (α.permuted σ) (β.permuted σ)) : Iso α β := ⟨f.1, fun l => by
  have h : f.1.φ '' α.P (σ (σ.symm l)) = β.P (σ (σ.symm l)) := f.2 (σ.symm l)
  rwa [σ.apply_symm_apply] at h⟩

lemma Iso.permuted_apply (f : Iso α β) (x : α.X.S) : (f.permuted σ).φ x = f.φ x := rfl

lemma Iso.unpermuted_apply (f : Iso (α.permuted σ) (β.permuted σ)) (x : α.X.S) : (f.unpermuted σ).φ x = f.φ x := rfl

lemma aut_permuted_le (α : MarkedSurface L) : (α.permuted σ).Aut ≤ α.Aut := fun g hg => (Iso.unpermuted σ ⟨g, hg⟩).2

lemma aut_le_permuted (α : MarkedSurface L) : α.Aut ≤ (α.permuted σ).Aut := fun g hg => (Iso.permuted σ (⟨g, hg⟩ : Iso α α)).2

theorem Admissible.permuted (h : α.Admissible) : (α.permuted σ).Admissible where
  finite := marks_permuted σ α ▸ h.finite
  disjoint l l' hl := h.disjoint _ _ fun e => hl (σ.injective e)
  off_nodes := by rw [marks_permuted]; exact h.off_nodes

theorem IsStable.permuted (h : α.IsStable) : (α.permuted σ).IsStable :=
  @Finite.of_injective _ _ h (fun g : (α.permuted σ).Aut => (⟨g.1, aut_permuted_le σ α g.2⟩ : α.Aut))
    fun _ _ e => Subtype.ext (show _ from congrArg (fun u : α.Aut => u.1) e)

end MarkedSurface

open MarkedSurface

/-! ## 2. The space of isomorphism classes -/

/-- The stable surface with the marked points `P_{σ(l)}`. -/
def StableSurface.permuted (α : StableSurface L) : StableSurface L := ⟨α.surf.permuted σ, α.adm.permuted σ, α.stable.permuted σ⟩

/-- **The map `[S, j, (P_l), D] ↦ [S, j, (P_{σ(l)}), D]`** of the space of isomorphism classes. -/
def permuteModuli : Moduli L → Moduli L :=
  Quotient.map (StableSurface.permuted σ) fun _ _ ⟨f⟩ => ⟨f.permuted σ⟩

lemma permuteModuli_mk (α : MarkedSurface L) (h : α.Admissible) (h' : α.IsStable) :
    permuteModuli σ (Moduli.mk α h h') = Moduli.mk (α.permuted σ) (h.permuted σ) (h'.permuted σ) := rfl

private lemma mk_congr {α β : MarkedSurface L} (e : α = β) (h h' k k') : Moduli.mk α h h' = Moduli.mk β k k' := by
  subst e; rfl

lemma permuteModuli_symm (q : Moduli L) : permuteModuli σ.symm (permuteModuli σ q) = q := by
  obtain ⟨α, h, h', rfl⟩ := q.exists_rep
  exact mk_congr (permuted_symm σ α) _ _ _ _

lemma permuteModuli_apply_symm (q : Moduli L) : permuteModuli σ (permuteModuli σ.symm q) = q := permuteModuli_symm σ.symm q

lemma permuteModuli_mul (τ : Equiv.Perm L) (q : Moduli L) : permuteModuli τ (permuteModuli σ q) = permuteModuli (σ * τ) q := by
  obtain ⟨α, h, h', rfl⟩ := q.exists_rep
  rfl

lemma permuteModuli_one (q : Moduli L) : permuteModuli 1 q = q := by
  obtain ⟨α, h, h', rfl⟩ := q.exists_rep
  rfl

private lemma basicSet_permuted (κ : GluingProfile) (α : MarkedSurface L) (𝒟 : SmallDiskStructure α.X)
    (U : Set (AlmostComplexStructure E2 α.X.S)) (ε : ℝ) :
    permuteModuli σ '' basicSet κ α 𝒟 U ε = basicSet κ (α.permuted σ) 𝒟 U ε := by
  ext q
  constructor
  · rintro ⟨_, ⟨a, k, hk, h, h', h1, h2, rfl⟩, rfl⟩
    exact ⟨a, k, hk, h.permuted σ, h'.permuted σ, h1, h2, rfl⟩
  · rintro ⟨a, k, hk, h, h', h1, h2, rfl⟩
    have k1 : (α.glue 𝒟 (κ.par a) k hk).Admissible := permuted_symm σ (α.glue 𝒟 (κ.par a) k hk) ▸ h.permuted σ.symm
    have k2 : (α.glue 𝒟 (κ.par a) k hk).IsStable := permuted_symm σ (α.glue 𝒟 (κ.par a) k hk) ▸ h'.permuted σ.symm
    exact ⟨_, ⟨a, k, hk, k1, k2, h1, h2, rfl⟩, rfl⟩

private lemma isBasicDatum_permuted {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X}
    {U : Set (AlmostComplexStructure E2 α.X.S)} {ε : ℝ} (h : IsBasicDatum α 𝒟 U ε) : IsBasicDatum (α.permuted σ) 𝒟 U ε where
  adm := h.adm.permuted σ
  stable := h.stable.permuted σ
  mapsDisks g := h.mapsDisks (Subgroup.inclusion (aut_permuted_le σ α) g)
  off_marks := by rw [marks_permuted]; exact h.off_marks
  isOpen := h.isOpen
  mem := h.mem
  orient := h.orient
  pos := h.pos
  lt := h.lt

/-- **The map is a homeomorphism** for the topology of Theorem 2.2. -/
theorem continuous_permuteModuli : Continuous (permuteModuli σ) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨α, 𝒟, U, ε, h, rfl⟩
  have e : permuteModuli σ ⁻¹' basicSet .exponential α 𝒟 U ε = basicSet .exponential (α.permuted σ.symm) 𝒟 U ε := by
    refine Eq.trans (Set.ext fun q => ?_) (basicSet_permuted σ.symm _ _ _ _ _)
    refine ⟨fun hq => ⟨_, hq, permuteModuli_symm σ q⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact mem_preimage.2 ((permuteModuli_apply_symm σ q).symm ▸ hq)
  rw [e]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨α.permuted σ.symm, 𝒟, U, ε, isBasicDatum_permuted σ.symm h, rfl⟩

/-- The homeomorphism of the space of isomorphism classes. -/
def permuteModuliHomeomorph : Moduli L ≃ₜ Moduli L where
  toFun := permuteModuli σ
  invFun := permuteModuli σ.symm
  left_inv := permuteModuli_symm σ
  right_inv := permuteModuli_apply_symm σ
  continuous_toFun := continuous_permuteModuli σ
  continuous_invFun := continuous_permuteModuli σ.symm

/-- The type `(g, (m_l))` becomes `(g, (m_{σ(l)}))`; in particular the surfaces with one marked point for each label are preserved. -/
theorem permuteModuli_mem_typeSet {g : ℤ} {n : L → ℕ} {q : Moduli L} (h : q ∈ typeSet g n) :
    permuteModuli σ q ∈ typeSet g fun l => n (σ l) := by
  obtain ⟨α, h1, h2, rfl, h3, h4⟩ := h
  exact ⟨_, h1.permuted σ, h2.permuted σ, rfl, h3, fun l => h4 (σ l)⟩

/-! ## 3. Families -/

section Families

variable {κ : GluingProfile} {α β : MarkedSurface L} (F : LocalFamily α) (F' : LocalFamily β)

/-- **The family with the marked points in the other numbering.** -/
def LocalFamily.permuted : LocalFamily (α.permuted σ) := F.relabel (aut_permuted_le σ α) (marks_permuted σ α)

/-- **The members** are the members in the other numbering. -/
lemma LocalFamily.surf_permuted (κ : GluingProfile) (o : F.O) :
    (F.permuted σ).surf κ (show (F.permuted σ).O from o) = (F.surf κ o).permuted σ := rfl

/-- The numberings compose. -/
lemma LocalFamily.permuted_permuted (τ : Equiv.Perm L) : (F.permuted σ).permuted τ = F.permuted (σ * τ) := rfl

lemma LocalFamily.permuted_one : F.permuted 1 = F := rfl

variable {F}

private lemma cls_permuted (hα : α.Admissible) (hst : ∀ o, (F.surf κ o).IsStable) (o : F.O) (h h') :
    (F.permuted σ).cls κ h h' (show (F.permuted σ).O from o) = permuteModuli σ (F.cls κ hα hst o) := rfl

/-- The frozen families do not depend on the numbering. -/
private def frozenPermuted {o₀ : F.O} (S : F.FrozenFamily κ o₀) :
    (F.permuted σ).FrozenFamily κ (show (F.permuted σ).O from o₀) where
  k := S.k
  k_zero := S.k_zero
  smooth := S.smooth
  f := S.f
  iso := by
    refine Filter.Eventually.mono S.iso fun t ht => ?_
    obtain ⟨φ, hφ⟩ := ht
    exact ⟨φ.permuted σ, hφ⟩
  core := S.core
  f_zero := S.f_zero
  coreSmooth := S.coreSmooth

private lemma isComplex_unpermuted (h : (F.permuted σ).𝔡.IsComplex) : F.𝔡.IsComplex := by
  have key : ∀ Z : Set α.X.S, Z = α.Z → (∀ v (hv : v ∈ F.𝔡.V) (δ : F.𝔡.E),
      ks F.𝔡.j Z (F.𝔡.smooth v hv) (Complex.I • δ) = Complex.I • ks F.𝔡.j Z (F.𝔡.smooth v hv) δ) → F.𝔡.IsComplex := by
    rintro _ rfl h; exact h
  exact key _ (Z_relabel (P := fun l => α.P (σ l)) (marks_permuted σ α)) h

/-- **The family in the other numbering is uniformizing** (Definition 2.12). -/
theorem IsUniformizing.permuted (h : IsUniformizing κ F) : IsUniformizing κ (F.permuted σ) where
  adm := h.adm.permuted σ
  stable o := (h.stable o).permuted σ
  isOpenMap := (permuteModuliHomeomorph σ).isOpenMap.comp h.isOpenMap
  continuous := (continuous_permuteModuli σ).comp h.continuous
  iso o o' φ := by
    obtain ⟨g, h1, h2⟩ := h.iso o o' (Iso.unpermuted σ φ)
    exact ⟨⟨g.1, aut_le_permuted σ α g.2⟩, h1, h2⟩
  kodaira o₀ := by
    obtain ⟨S, h1, h2⟩ := h.kodaira o₀
    have key : ∀ Z : Set (F.surf κ o₀).X.S, (F.surf κ o₀).Z = Z → Bijective (ks S.k Z S.smooth) ∧
        (κ = .logarithmic → F.𝔡.IsComplex → ∀ w, ks S.k Z S.smooth (Complex.I • w) = Complex.I • ks S.k Z S.smooth w) := by
      rintro _ rfl; exact ⟨h1, h2⟩
    have h3 := key _ (Z_relabel (α := F.surf κ o₀) (P := fun l => (F.surf κ o₀).P (σ l)) (marks_permuted σ (F.surf κ o₀))).symm
    exact ⟨frozenPermuted σ S, h3.1, fun e hc => h3.2 e (isComplex_unpermuted σ hc)⟩

/-- **The family in the other numbering has the universal property** (Theorem 2.19). -/
theorem IsUniversalFamily.permuted (h : IsUniversalFamily κ F) : IsUniversalFamily κ (F.permuted σ) :=
  (h.toIsUniformizing.permuted σ).isUniversalFamily h.short

variable {F'}

/-- **The transition germs do not depend on the numbering.** -/
theorem IsTransition.permuted {μ : F.O → F'.O} {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} {o₀ : F.O}
    (h : IsTransition κ F F' μ f o₀) : IsTransition κ (F.permuted σ) (F'.permuted σ) μ f o₀ where
  iso := by
    obtain ⟨φ, hφ⟩ := h.iso
    exact ⟨φ.permuted σ, hφ⟩
  continuousAt := h.continuousAt
  smooth := h.smooth
  coreSmooth := h.coreSmooth

end Families

end GWMemoir.General
