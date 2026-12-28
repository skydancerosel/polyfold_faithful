import SFT.Invariance.BlockCharts
import SFT.Invariance.SphereClass

/-!
# The product of multisections along the parts `b_c ⊔ c₀`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.3.

Let `x` be an object over a building with one floor and a marked sphere `c₀`, with compatible charts at the building and at the unions `b_c ⊔ c₀`. Let `Λ_c` be end-blind multisections near the parts `b_c ⊔ c₀` without perturbation on the marked sphere.

* `BlockCharts.sec`: the sum of the extensions by `0` of local sections `s_c` along the parts.
* **`BlockCharts.exists_sections`**: if `Λ` is given near `x` by the product formula, `Λ(e) = ∏_c Λ_c(e|_{b_c ⊔ c₀})` if `e = 0` on the marked sphere, and `Λ(e) = 0` otherwise, then the sums of the local sections of the factors are the local sections of `Λ`, with the products of the weights; they are end-blind, and their restrictions to `b_c ⊔ c₀` are the given sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation StrongPolyfoldBundle PreChart.UnionFam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The marked sphere and the restrictions -/

/-- **A form over `p` is `0` on the marked sphere if and only if its restriction to a union which contains the sphere is.** -/
theorem PreChart.UnionFam.sphereZero_res_iff {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {F : D.UnionFam β hβ} {S : D.Dom hβ} {p : (D.chart S).Sp 0} (K : (D.chart S).FormData) {T : Set I} {hT : T.Nonempty} (K₁ : (F.X T hT).FormData) {c₀ : I} (hc : c₀ ∈ T)
    (P : (F.part T hT).PieceIso S (F.S T hT) p (F.κ S T hT p)) (hm : ∀ x ∈ (ChartData.glued p P.hp).data.sphereMark, x.1 = c₀) {ξ : (D.chart S).Fm 0} (hξ : ξ ∈ K.model.fib ⟨p, P.hp⟩) (hξ' : F.res T hT 0 ξ ∈ K₁.model.fib ⟨_, P.hq⟩) :
    SphereZero (K₁.formOf ⟨_, P.hq⟩ _ hξ') ↔ SphereZero (K.formOf ⟨p, P.hp⟩ ξ hξ) := by
  obtain ⟨h1, h2⟩ := P.exists_formOf K K₁ ξ hξ
  have h3 : (ChartData.glued p P.hp).data.sphereMark ⊆ ChartData.pr (X := D.chart S) p '' (range (F.P T hT).e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := by
    refine fun ζ hζ => (partSet_eq T hT).superset ?_
    exact show ζ.1 ∈ T from (hm ζ hζ).symm ▸ hc
  refine Iff.trans ?_ (sphereZero_resPart P.hW h3 _)
  rw [show K₁.formOf ⟨_, P.hq⟩ _ hξ' = _ from h2]
  exact ⟨fun h => by have := SphereZero.iso P.Φ.symm h; rwa [actCLE_symm] at this, fun h => h.iso P.Φ⟩

theorem PreChart.UnionFam.κ_center {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {F : D.UnionFam β hβ} {S : D.Dom hβ} (T : Set I) (hT : T.Nonempty) : F.κ S T hT (D.chart S).center = (F.X T hT).center := by
  rw [κ, (F.part T hT).res_center S (F.S T hT)]
  exact (F.X T hT).retr.apply_eq_self_of_mem_retract (F.X T hT).center_mem

theorem PreChart.UnionFam.tendsto_κ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {F : D.UnionFam β hβ} {S : D.Dom hβ} (T : Set I) (hT : T.Nonempty) : Tendsto (F.κ S T hT) (𝓝 (D.chart S).center) (𝓝 (F.X T hT).center) := by
  have h1 : ContinuousAt (F.X T hT).retr (F.X T hT).center := (F.X T hT).retr.isScSmooth.isSc1.isSc0.continuousOn_base.continuousAt
    (((F.part T hT).isOpen_retr_U (F.S T hT)).mem_nhds ((F.X T hT).retr.retract_subset (F.X T hT).center_mem))
  have h2 : Tendsto (F.part T hT).res (𝓝 (D.chart S).center) (𝓝 (F.X T hT).center) := by
    have := (F.part T hT).continuous_res.tendsto (D.chart S).center
    rwa [(F.part T hT).res_center S (F.S T hT)] at this
  have h3 := h1.tendsto.comp h2
  rwa [(F.X T hT).retr.apply_eq_self_of_mem_retract (F.X T hT).center_mem] at h3

/-! ## 2. The sections -/

namespace BlockCharts

variable {R : CRRep δ} {x : R.S.A.Obj} (G : BlockCharts R x)

/-- The components besides the marked sphere. -/
abbrev Ix := {c : G.I // c ≠ G.c₀}

/-- The trivialization at `x`. -/
abbrev T : ChartTriv R x := G.t.toTriv

/-- The union of the component `c` and the marked sphere. -/
abbrev pr (c : G.Ix) : Set G.I := pairSet G.c₀ c.1

theorem pr_ne (c : G.Ix) : (G.pr c).Nonempty := pairSet_nonempty _ _

/-- The object over the part. -/
abbrev xc (c : G.Ix) : R.S.A.Obj := G.x' (G.pr c) (G.pr_ne c)

/-- The trivialization at the part. -/
abbrev Tc (c : G.Ix) : ChartTriv R (G.xc c) := (G.t' (G.pr c) (G.pr_ne c)).toTriv

/-- The part of the point `p`. -/
abbrev q (c : G.Ix) (p : (G.D.chart G.S).Sp 0) : (G.F.X (G.pr c) (G.pr_ne c)).Sp 0 := G.F.κ G.S (G.pr c) (G.pr_ne c) p

/-- The vector of the section `s` at the part of `p`. -/
def vecAt (c : G.Ix) (s : R.S.A.Obj → R.S.A.W) (p : (G.D.chart G.S).Sp 0) : (G.F.X (G.pr c) (G.pr_ne c)).Fm 0 := (G.Tc c).vec (s ((G.Tc c).objAt (G.q c p)))

open Classical in
/-- **The sum of the extensions of the sections `s_c` along the parts.** -/
def sec (s : G.Ix → R.S.A.Obj → R.S.A.W) (p : (G.D.chart G.S).Sp 0) : (G.D.chart G.S).Fm 0 := ∑ c : G.Ix, G.F.cut G.c₀ c.1 0 (G.vecAt c (s c) p)

/-- **The conditions at a point `y` near `x`**, for local sections `s_c` over the sets `O_c`. -/
structure Good (Oc : G.Ix → Set R.S.A.Obj) (p : (G.D.chart G.S).Sp 0) : Prop where
  mem : p ∈ (G.D.chart G.S).O
  near : G.F.Near G.S p
  marked : (ChartData.glued p mem).IsMarked
  marks : ∀ z ∈ (ChartData.glued p mem).data.sphereMark, z.1 = G.c₀
  tgt : ∀ c, (ULift.up ⟨G.q c p, κ_mem near _ (G.pr_ne c)⟩ : (G.Tc c).i.X.Space) ∈ (G.Tc c).V'
  obj : ∀ c, (G.Tc c).objAt (G.q c p) ∈ Oc c

namespace Good

variable {G} {Oc : G.Ix → Set R.S.A.Obj} {p : (G.D.chart G.S).Sp 0} (h : G.Good Oc p) {s : G.Ix → R.S.A.Obj → R.S.A.W}

include h

/-- The part `q_c` is a member of its chart. -/
theorem hq (c : G.Ix) : G.q c p ∈ (G.F.X (G.pr c) (G.pr_ne c)).O := κ_mem h.near _ (G.pr_ne c)

theorem top : (ChartData.glued p h.mem).data.top = 0 := by
  have : IsEmpty (Fin (G.D.chart G.S).B.top) := ⟨fun m => absurd (G.top ▸ m.2 : m.1 < 0) (Nat.not_lt_zero _)⟩
  rw [ChartData.glued_top h.mem, Finset.univ_eq_empty]; rfl

/-- **The part `b_c ⊔ c₀` of `Ψ(p)` has a marked sphere.** -/
theorem marked_part (c : G.Ix) : (ChartData.glued (G.q c p) (h.hq c)).IsMarked := by
  obtain ⟨f⟩ := nonempty_iso_comp h.marks h.marked h.top h.near c.1 G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData
  exact (comp_isMarked h.marked h.top _).iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt

section Sections

variable (hO : ∀ c, Oc c ⊆ (G.Tc c).V) (hs : ∀ c, ∀ y ∈ Oc c, R.S.A.P (s c y) = y)
include hO hs

/-- The vector of the section lies in the fibre over the part. -/
theorem vecAt_mem (c : G.Ix) : G.vecAt c (s c) p ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, h.hq c⟩ := by
  have h1 := (G.Tc c).vec_mem (hO c (h.obj c)) (hs c _ (h.obj c))
  rwa [(G.Tc c).pt_objAt (h.hq c) (h.tgt c)] at h1

theorem secForm_eq (c : G.Ix) : (G.Tc c).secForm (s c) (G.q c p) (h.hq c) = (G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ (h.vecAt_mem hO hs c) := (G.Tc c).wForm_eq (h.vecAt_mem hO hs c)

/-- **The sum of the extensions lies in the fibre over `p`.** -/
theorem sec_mem : G.sec s p ∈ G.K.model.fib ⟨p, h.mem⟩ :=
  Submodule.sum_mem _ fun c _ => cut_mem G.K.toFormData (fun T hT => (G.K' T hT).toFormData) h.near h.mem c.2 (h.vecAt_mem hO hs c)

variable (hz : ∀ c, SphereZero ((G.Tc c).secForm (s c) (G.q c p) (h.hq c)))
include hz

/-- The vector of the section is the restriction of a form which is `0` on the marked sphere. -/
theorem exists_lift (c : G.Ix) : ∃ ξ : (formSc G.N δ G.hB) 0, G.F.res _ (G.pr_ne c) 0 ξ = G.vecAt c (s c) p ∧ G.F.res {G.c₀} (singleton_nonempty _) 0 ξ = 0 := by
  obtain ⟨ξ, h1, h2⟩ := exists_fib_res G.K.toFormData (fun T hT => (G.K' T hT).toFormData) h.near h.mem (h.vecAt_mem hO hs c)
  refine ⟨ξ, h2, ?_⟩
  obtain ⟨P⟩ := h.near.nonempty_pieceIso h.mem _ (G.pr_ne c)
  have h3 : G.F.res _ (G.pr_ne c) 0 ξ ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, h.hq c⟩ := h2.symm ▸ h.vecAt_mem hO hs c
  have h4 : SphereZero ((G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ h3) := by
    have h5 : (G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ h3 = (G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ (h.vecAt_mem hO hs c) := by congr 1
    rw [h5, ← h.secForm_eq hO hs c]; exact hz c
  have h6 := (sphereZero_res_iff G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData (Or.inr rfl) P h.marks h1 h3).1 h4
  exact (sphereZero_iff G.K.toFormData h.marks h.marked h.near h1 (G.K' _ _).toFormData).1 h6

/-- **The forms over `p` with the restrictions `s_c` which are `0` on the marked sphere**: this is the sum of the extensions only. -/
theorem eq_sec_iff (ξ : (formSc G.N δ G.hB) 0) : (G.F.res {G.c₀} (singleton_nonempty _) 0 ξ = 0 ∧ ∀ c : G.Ix, G.F.res _ (G.pr_ne c) 0 ξ = G.vecAt c (s c) p) ↔ ξ = G.sec s p := eq_sum_iff (h.exists_lift hO hs hz) ξ

theorem res_sec (c : G.Ix) : G.F.res _ (G.pr_ne c) 0 (G.sec s p) = G.vecAt c (s c) p := ((h.eq_sec_iff hO hs hz _).2 rfl).2 c

theorem res_sec_zero : G.F.res {G.c₀} (singleton_nonempty _) 0 (G.sec s p) = 0 := ((h.eq_sec_iff hO hs hz _).2 rfl).1

/-- The form of the sum is `0` on the marked sphere. -/
theorem eval_sec_sphere {ζ : (ChartData.glued p h.mem).dom.S} (hζ : ζ.1 = G.c₀) (v : E2) : (G.K.formOf ⟨p, h.mem⟩ _ (h.sec_mem hO hs)).eval ζ v = 0 := by
  obtain ⟨P⟩ := h.near.nonempty_pieceIso h.mem {G.c₀} (singleton_nonempty _)
  exact (res_eq_zero_iff G.K.toFormData P (h.sec_mem hO hs) (G.K' _ _).toFormData).1 (h.res_sec_zero hO hs hz) ζ hζ v

/-- **The form of the sum on the part `b_c ⊔ c₀` is the form of `s_c`.** -/
theorem eval_sec (c : G.Ix) (P : (G.F.part (G.pr c) (G.pr_ne c)).PieceIso G.S (G.F.S (G.pr c) (G.pr_ne c)) p (G.q c p)) (ζ : (ChartData.glued _ P.hq).dom.S) (v : E2) :
    ((G.Tc c).secForm (s c) (G.q c p) (h.hq c)).eval ζ v = (G.K.formOf ⟨p, h.mem⟩ _ (h.sec_mem hO hs)).eval (P.inc ζ) (tm _ _ P.inc ζ v) := by
  have h2 := h.res_sec hO hs hz c
  have h1 : G.F.res _ (G.pr_ne c) 0 (G.sec s p) ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, h.hq c⟩ := h2.symm ▸ h.vecAt_mem hO hs c
  have h5 : (G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ h1 = (G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ (h.vecAt_mem hO hs c) := by congr 1
  rw [h.secForm_eq hO hs c, ← h5]
  exact P.eval_formOf G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData _ (h.sec_mem hO hs) h1 ζ v

end Sections

end Good

theorem vecAt_mem_of {G : BlockCharts R x} (c : G.Ix) {p : (G.D.chart G.S).Sp 0} (hq : G.q c p ∈ (G.F.X (G.pr c) (G.pr_ne c)).O) (ht : (ULift.up ⟨G.q c p, hq⟩ : (G.Tc c).i.X.Space) ∈ (G.Tc c).V') {O : Set R.S.A.Obj} (ho : (G.Tc c).objAt (G.q c p) ∈ O) (hO : O ⊆ (G.Tc c).V)
    {s : R.S.A.Obj → R.S.A.W} (hs : ∀ y ∈ O, R.S.A.P (s y) = y) : G.vecAt c s p ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, hq⟩ := by
  have h1 := (G.Tc c).vec_mem (hO ho) (hs _ ho)
  rwa [(G.Tc c).pt_objAt hq ht] at h1

/-- **The conditions hold near `x`.** -/
theorem eventually_good {Oc : G.Ix → Set R.S.A.Obj} (hO : ∀ c, IsOpen (Oc c)) (hx : ∀ c, G.xc c ∈ Oc c) : ∀ᶠ p in 𝓝 (G.D.chart G.S).center, ∀ hp : p ∈ (G.D.chart G.S).O, (ChartData.glued p hp).IsMarked → G.Good Oc p := by
  have h1 : ∀ᶠ p in 𝓝 (G.D.chart G.S).center, ∀ c : G.Ix, ∀ hr : G.q c p ∈ (G.Tc c).i.X.O, (ULift.up ⟨G.q c p, hr⟩ : (G.Tc c).i.X.Space) ∈ (G.Tc c).V' ∧ (G.Tc c).objAt (G.q c p) ∈ Oc c :=
    eventually_all.2 fun c => (tendsto_κ (F := G.F) (S := G.S) _ (G.pr_ne c)).eventually ((G.Tc c).eventually_objAt (G.t' _ (G.pr_ne c)).center (hO c) (hx c))
  filter_upwards [h1, eventually_near (F := G.F) (S := G.S) G.top, G.marks] with p a1 a2 a3 hp hm
  exact ⟨hp, a2, hm, a3 hp, fun c => (a1 c _).1, fun c => (a1 c (κ_mem a2 _ (G.pr_ne c))).2⟩

set_option maxHeartbeats 1000000 in
/-- **The sum of the extensions of sc⁺-sections is an sc⁺-section.** -/
theorem isScPlusSectionOn_sec {Oc : G.Ix → Set R.S.A.Obj} (hO : ∀ c, Oc c ⊆ (G.Tc c).V) {s : G.Ix → R.S.A.Obj → R.S.A.W} (hs : ∀ c, IsScPlusSectionOn R.S.A (s c) (Oc c)) {N : Set ((G.D.chart G.S).Sp 0)} (hN : IsOpen N)
    (hn : ∀ p ∈ N, G.F.Near G.S p) (hg : ∀ p ∈ N, p ∈ (G.D.chart G.S).O → G.Good Oc p) : IsScPlusSectionOn R.S.A (G.T.ofVec (G.sec s)) (G.T.V ∩ {y | (G.T.pt y).1 ∈ N}) := by
  have h0 : IsRelOpenInQuadrant (G.D.chart G.S).Sp {x | ∀ m, 0 ≤ x.1.1 m} (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := ⟨(G.D.chart G.S).retr.relOpen.isPartialQuadrant, N, hN, rfl⟩
  have h1 : ∀ c : G.Ix, IsScSmooth (E := (G.D.chart G.S).Sp) (F := (G.F.X _ (G.pr_ne c)).Sp) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (G.q c) := fun c =>
    IsScSmooth.comp h0.isScDomain (G.F.X _ (G.pr_ne c)).retr.isScDomain (G.F.X _ (G.pr_ne c)).retr.isScSmooth (IsScSmooth.comp h0.isScDomain (isScDomain_univ _) (G.F.part _ (G.pr_ne c)).isScSmooth_res (isScSmooth_id h0.isScDomain) (mapsTo_univ _ _))
      fun p hp => (hn p hp.1).dom _ _
  have h2 : ∀ c : G.Ix, ScFibMap (E := (G.D.chart G.S).Sp) (F := (G.F.X _ (G.pr_ne c)).Fm) (F' := (G.D.chart G.S).Fm) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) fun _ => G.F.cut G.c₀ c.1 0 := fun c => ScFibMap.const h0 _
  classical
  exact isScPlusSectionOn_branch G.T G.Tc hO hs hN h1 h2 (fun c p hp hpO => ⟨(hg p hp hpO).hq c, (hg p hp hpO).tgt c, (hg p hp hpO).obj c⟩)
    fun c p hp hpO h ζ hζ => cut_mem G.K.toFormData (fun T hT => (G.K' T hT).toFormData) (hg p hp hpO).near hpO c.2 hζ

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The product of multisections**: the local sections are the sums of the extensions of the local sections of the factors, and the weights are the products. The sections are end-blind. -/
theorem exists_sections {Λc : G.Ix → FormSpace δ → ℚ≥0} (hc : ∀ c, (sphereClass R).mem (pullΛ R (Λc c)) (G.xc c)) {Oc₀ : G.Ix → Set R.S.A.Obj} (hOc₀ : ∀ c, IsOpen (Oc₀ c)) (hxc₀ : ∀ c, G.xc c ∈ Oc₀ c)
    {Λ : FormSpace δ → ℚ≥0} {O₀ : Set R.S.A.Obj} (hO₀ : IsOpen O₀) (hx₀ : x ∈ O₀) (hm : ∀ y ∈ O₀, y ∈ G.T.V → (G.T.bld y).IsMarked)
    (hΛ : ∀ y ∈ O₀, y ∈ G.T.V → ∀ (h : G.Good Oc₀ (G.T.pt y).1) (ξ : (G.D.chart G.S).Fm 0) (hξ : ξ ∈ G.K.model.fib (G.T.pt y)) (hξ' : ∀ c : G.Ix, G.F.res _ (G.pr_ne c) 0 ξ ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, h.hq c⟩),
      Λ (formClass (G.T.bld y) (G.K.formOf (G.T.pt y) ξ hξ)) = if G.F.res {G.c₀} (singleton_nonempty _) 0 ξ = 0 then ∏ c : G.Ix, Λc c (formClass _ ((G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ (hξ' c))) else 0) :
    ∃ (O : Set R.S.A.Obj) (Oc : G.Ix → Set R.S.A.Obj) (k : G.Ix → ℕ) (s : ∀ c, Fin (k c) → R.S.A.Obj → R.S.A.W) (σ : ∀ c, Fin (k c) → ℚ≥0) (L : ℝ),
      (∀ c, IsOpen (Oc c) ∧ G.xc c ∈ Oc c ∧ Oc c ⊆ (G.Tc c).V ∧ Oc c ⊆ Oc₀ c ∧ IsLocalRepOn R.S.A (pullΛ R (Λc c)) (Oc c) (s c) (σ c)) ∧ IsOpen O ∧ x ∈ O ∧ O ⊆ G.T.V ∧ O ⊆ O₀ ∧ (∀ y ∈ O, G.Good Oc (G.T.pt y).1) ∧
      IsLocalRepOn R.S.A (pullΛ R Λ) O (fun j => G.T.ofVec (G.sec fun c => s c ((Fintype.equivFin (∀ c, Fin (k c))).symm j c))) (fun j => ∏ c, σ c ((Fintype.equivFin (∀ c, Fin (k c))).symm j c)) ∧
      (∀ y ∈ O, ∀ i : ∀ c, Fin (k c), G.F.res {G.c₀} (singleton_nonempty _) 0 (G.sec (fun c => s c (i c)) (G.T.pt y).1) = 0 ∧ ∀ c, G.F.res _ (G.pr_ne c) 0 (G.sec (fun c => s c (i c)) (G.T.pt y).1) = G.vecAt c (s c (i c)) (G.T.pt y).1) ∧
      ∀ i : ∀ c, Fin (k c), G.T.IsBlind G.T.i.X.𝓕.𝔅.chart L O (G.T.ofVec (G.sec fun c => s c (i c))) := by
  choose O₁ k s σ W ℓ o1 o2 o3 o4 o5 o6 o7 o8 o9 using fun c => (G.Tc c).exists_blindSections (G.t' _ (G.pr_ne c)).center (hc c).1
  choose Z z1 z2 z3 using fun c => _root_.mem_nhds_iff.1 (hc c).2
  let Oc : G.Ix → Set R.S.A.Obj := fun c => (O₁ c ∩ Z c) ∩ Oc₀ c
  have q1 : ∀ c, IsOpen (Oc c) := fun c => ((o1 c).inter (z2 c)).inter (hOc₀ c)
  have q2 : ∀ c, G.xc c ∈ Oc c := fun c => ⟨⟨o2 c, z3 c⟩, hxc₀ c⟩
  have q3 : ∀ c, Oc c ⊆ (G.Tc c).V := fun c y hy => o3 c hy.1.1
  have q4 : ∀ c, IsLocalRepOn R.S.A (pullΛ R (Λc c)) (Oc c) (s c) (σ c) := fun c => ⟨(o4 c).1, fun i => ((o4 c).2.1 i).mono (q1 c) fun y hy => hy.1.1, (o4 c).2.2.1, fun w hw => (o4 c).2.2.2 w hw.1.1⟩
  have q5 : ∀ (i : ∀ c, Fin (k c)) c, ∀ y ∈ Oc c, R.S.A.P (s c (i c) y) = y := fun i c => ((q4 c).2.1 (i c)).1
  have hmk : ∀ᶠ r in 𝓝 (G.D.chart G.S).center, ∀ hr : r ∈ (G.D.chart G.S).O, (ChartData.glued r hr).IsMarked := by
    filter_upwards [G.T.eventually_objAt G.t.center hO₀ hx₀] with r hr hrO
    exact G.T.of_objAt (P := fun r hr => (ChartData.glued r hr).IsMarked) hrO (hr hrO).1 (hm _ (hr hrO).2 (G.T.objAt_mem hrO (hr hrO).1))
  obtain ⟨N, hN, n1, n2⟩ := _root_.mem_nhds_iff.1 ((G.eventually_good q1 q2).and (hmk.and (eventually_near (F := G.F) (S := G.S) G.top)))
  have hgN : ∀ p ∈ N, p ∈ (G.D.chart G.S).O → G.Good Oc p := fun p hp hpO => (hN hp).1 hpO ((hN hp).2.1 hpO)
  have hcen : (G.T.pt x).1 = (G.D.chart G.S).center := congrArg (fun z : G.T.i.X.Space => z.down.1) G.t.center
  let O : Set R.S.A.Obj := (G.T.V ∩ {y | (G.T.pt y).1 ∈ N}) ∩ O₀
  have hO : IsOpen O := (G.T.iso.base.isScSmoothOn.continuousOn.isOpen_inter_preimage G.T.iso.base.isOpen_source (n1.preimage (continuous_subtype_val.comp continuous_uliftDown) : IsOpen {y : G.T.i.X.Space | y.down.1 ∈ N})).inter hO₀
  have hgood : ∀ y ∈ O, G.Good Oc (G.T.pt y).1 := fun y hy => hgN _ hy.1.2 (G.T.pt y).2
  -- the forms of the sections of the factors vanish on the marked sphere
  have hz : ∀ y ∈ O, ∀ (h : G.Good Oc (G.T.pt y).1) (i : ∀ c, Fin (k c)) c, SphereZero ((G.Tc c).secForm (s c (i c)) (G.q c (G.T.pt y).1) (h.hq c)) := by
    intro y hy h i c
    refine (G.Tc c).of_objAt (P := fun r hr => (ChartData.glued r hr).IsMarked → SphereZero ((G.Tc c).secForm (s c (i c)) r hr)) (h.hq c) (h.tgt c) (fun hmk => ?_) (h.marked_part c)
    have h1 := h.obj c
    have h2 := q5 i c _ h1
    rw [(G.Tc c).secForm_pt (q3 c h1) ⟨_, h2⟩ rfl]
    refine (mem_sphereVec_iff (q3 c h1) ⟨_, h2⟩).1 (z1 c h1.1.2 ⟨_, h2⟩ ?_) hmk
    rw [show pullΛ R (Λc c) (s c (i c) ((G.Tc c).objAt (G.q c (G.T.pt y).1))) = _ from (q4 c).2.2.2 _ (by rw [h2]; exact h1), h2]
    exact lt_of_lt_of_le (by rw [if_pos rfl]; exact (q4 c).1 (i c)) (Finset.single_le_sum (f := fun j => if s c (i c) ((G.Tc c).objAt (G.q c (G.T.pt y).1)) = s c j ((G.Tc c).objAt (G.q c (G.T.pt y).1)) then σ c j else 0) (fun _ _ => bot_le) (Finset.mem_univ (i c)))
  have hP : ∀ (i : ∀ c, Fin (k c)) y, R.S.A.P (G.T.ofVec (G.sec fun c => s c (i c)) y) = y := fun i y => G.T.isSection_ofVec _ y
  have hform : ∀ y (hy : y ∈ O), ∀ (i : ∀ c, Fin (k c)) (w : R.S.A.P ⁻¹' {y}), w.1 = G.T.ofVec (G.sec fun c => s c (i c)) y → Building.Forms.up _ (G.T.form y w) = G.K.formOf (G.T.pt y) _ ((hgood y hy).sec_mem q3 (q5 i)) := fun y hy i w hw =>
    G.T.up_form_ofVec _ hy.1.1 ((hgood y hy).sec_mem q3 (q5 i)) w hw
  let ε := Fintype.equivFin (∀ c, Fin (k c))
  -- the points at which the form of the sum is not zero
  have hsupp : ∀ y ∈ O, ∀ (i : ∀ c, Fin (k c)) (w : R.S.A.P ⁻¹' {y}), w.1 = G.T.ofVec (G.sec fun c => s c (i c)) y → ∀ ζ, (G.T.form y w).1 ζ ≠ 0 →
      ∃ (c : G.Ix) (z : (NodedSurface.sigma (G.F.P (G.pr c) (G.pr_ne c)).Y₁).S), (G.F.P (G.pr c) (G.pr_ne c)).e z ∈ MultiDisks.dom G.T.i.X.𝓕.𝔅.𝒟 (gluePar (G.T.pt y).1.1) ∧ G.T.i.X.pr (G.T.pt y).1 ((G.F.P (G.pr c) (G.pr_ne c)).e z) = ζ ∧ ((G.F.P (G.pr c) (G.pr_ne c)).e z).1 = c.1 ∧
        z ∈ (W c ∪ discPart (X := (G.Tc c).i.X.Srf) (G.Tc c).i.X.𝓕.𝔅.chart (G.Tc c).i.X.freePts (ℓ c))ᶜ := by
    intro y hy i w hw ζ hne
    have h := hgood y hy
    have e1 := hform y hy i w hw
    obtain ⟨v, hv⟩ : ∃ v, (G.K.formOf (G.T.pt y) _ (h.sec_mem q3 (q5 i))).eval ζ v ≠ 0 := by
      by_contra h2
      push Not at h2
      exact hne (ContinuousLinearMap.ext fun v => (congrArg (fun e : (G.T.bld y).Forms => e.eval ζ v) e1).trans (h2 v))
    have h3 : ζ.1 ≠ G.c₀ := fun h4 => hv (h.eval_sec_sphere q3 (q5 i) (hz y hy h i) h4 v)
    let c : G.Ix := ⟨ζ.1, h3⟩
    obtain ⟨P⟩ := h.near.nonempty_pieceIso h.mem _ (G.pr_ne c)
    obtain ⟨ζ', hζ'⟩ := exists_inc P (ζ := ζ) (Or.inl rfl)
    obtain ⟨v', rfl⟩ := P.exists_tm_inc ζ' v
    have h5 : ((G.Tc c).secForm (s c (i c)) (G.q c (G.T.pt y).1) (h.hq c)).eval ζ' v' ≠ 0 := by
      rw [h.eval_sec q3 (q5 i) (hz y hy h i) c P ζ' v', hζ']; exact hv
    obtain ⟨z, a1, a2, a3⟩ := o8 c (i c) _ (h.hq c) (h.tgt c) (h.obj c).1.1 ζ' v' h5
    have a4 : ChartData.pr (X := G.D.chart G.S) (G.T.pt y).1 ((G.F.P (G.pr c) (G.pr_ne c)).e z) = ζ := by
      rw [← hζ', ← a2]; exact (P.inc_pr a1).symm
    exact ⟨c, z, (P.mem_dom_iff z).1 a1, a4, congrArg Sigma.fst a4, a3⟩
  -- the depth
  obtain ⟨M', hM'⟩ := (Set.finite_range ℓ).bddAbove
  let M : ℝ := max M' 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ c, ℓ c ≤ M := fun c => (hM' (mem_range_self c)).trans (le_max_left _ _)
  have hdisc : ∀ c {L : ℝ}, M ≤ L → (G.F.P (G.pr c) (G.pr_ne c)).e ⁻¹' discPart (X := G.T.i.X.Srf) G.T.i.X.𝓕.𝔅.chart G.T.i.X.freePts L ⊆ discPart (X := (G.Tc c).i.X.Srf) (G.Tc c).i.X.𝓕.𝔅.chart (G.Tc c).i.X.freePts (ℓ c) := fun c L hL =>
    ((G.F.part (G.pr c) (G.pr_ne c)).preimage_discPart G.top (hM0.trans hL)).trans (discPart_anti _ _ ((hM c).trans hL))
  have hemb : ∀ c, IsEmb (X := NodedSurface.sigma G.Y) (Y := NodedSurface.sigma (G.F.P (G.pr c) (G.pr_ne c)).Y₁) (G.F.P (G.pr c) (G.pr_ne c)).e := fun c => (G.F.part (G.pr c) (G.pr_ne c)).hR.emb
  -- the neighbourhood of the nodes
  let W' : Set (NodedSurface.sigma G.Y).S := {z | z.1 = G.c₀} ∪ ⋃ c, (G.F.P (G.pr c) (G.pr_ne c)).e '' (W c ∩ {z | ((G.F.P (G.pr c) (G.pr_ne c)).e z).1 = c.1})
  have hW'o : IsOpen W' := (NodedSurface.isClopen_fst _).isOpen.union (isOpen_iUnion fun c => (hemb c).emb.isOpenMap _ ((o5 c).inter ((NodedSurface.isClopen_fst c.1).isOpen.preimage (hemb c).emb.continuous)))
  have hW'n : (NodedSurface.sigma G.Y).nodalPts ⊆ W' := by
    intro z hz
    by_cases h1 : z.1 = G.c₀
    · exact Or.inl h1
    · obtain ⟨c, hc⟩ : ∃ c : G.Ix, z.1 = c.1 := ⟨⟨z.1, h1⟩, rfl⟩
      obtain ⟨z', rfl⟩ := (G.F.mem_range (hT := G.pr_ne c) z).2 (Or.inl hc)
      have hzp : (G.F.P (G.pr c) (G.pr_ne c)).e z' ∉ G.B.punct := fun h2 => by
        have hBf := G.hB.isFlat G.top
        rw [BuildingData.punct, hBf.posAll, hBf.negAll] at h2
        exact Set.disjoint_left.1 G.hB.free_nodal (h2.elim Or.inr fun h3 => Or.inl (Or.inl h3)) hz
      have h2 := (G.F.part (G.pr c) (G.pr_ne c)).hR.of_mem_ends G.hB (Or.inr hz)
      exact Or.inr (mem_iUnion.2 ⟨c, z', ⟨o6 c (h2.resolve_left fun h3 => hzp (((G.F.part (G.pr c) (G.pr_ne c)).hR.punct z').2 h3)), hc⟩, rfl⟩)
  have hW'e : ∀ (c : G.Ix) (z : (NodedSurface.sigma (G.F.P (G.pr c) (G.pr_ne c)).Y₁).S), ((G.F.P (G.pr c) (G.pr_ne c)).e z).1 = c.1 → (G.F.P (G.pr c) (G.pr_ne c)).e z ∈ W' → z ∈ W c := by
    rintro c z h1 (h2 | h2)
    · exact absurd (h1.symm.trans h2) c.2
    · obtain ⟨c', z', ⟨h3, h4⟩, h5⟩ := mem_iUnion.1 h2
      obtain rfl : c' = c := Subtype.ext (h4.symm.trans ((congrArg Sigma.fst h5).trans h1))
      exact (hemb c').injective h5 ▸ h3
  refine ⟨O, Oc, k, s, σ, M + 1, fun c => ⟨q1 c, q2 c, q3 c, fun y hy => hy.2, q4 c⟩, hO, ⟨⟨G.T.mem, by change (G.T.pt x).1 ∈ N; rw [hcen]; exact n2⟩, hx₀⟩, fun y hy => hy.1.1, fun y hy => hy.2, hgood, ⟨fun j => Finset.prod_pos fun c _ => (q4 c).1 _, fun j => ?_, ?_, fun w hw => ?_⟩,
    fun y hy i => ⟨(hgood y hy).res_sec_zero q3 (q5 i) (hz y hy (hgood y hy) i), (hgood y hy).res_sec q3 (q5 i) (hz y hy (hgood y hy) i)⟩, fun i => ⟨fun y hy w hw ζ hζ => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, W', hW'o, fun z hz => hW'n hz.1, fun y hy w hw ζ hζ => ?_⟩⟩
  · exact (G.isScPlusSectionOn_sec q3 (fun c => (q4 c).2.1 (ε.symm j c)) n1 (fun p hp => (hN hp).2.2) hgN).mono hO fun y hy => hy.1
  · rw [ε.symm.sum_comp (fun i : ∀ c, Fin (k c) => ∏ c, σ c (i c)), ← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun c _ => (q4 c).2.2.1
  · obtain ⟨y, hy⟩ : ∃ y, y = R.S.A.P w := ⟨_, rfl⟩
    have hyO : y ∈ O := hy ▸ hw
    rw [← hy]
    have h := hgood y hyO
    have h' : G.Good Oc₀ (G.T.pt y).1 := ⟨h.mem, h.near, h.marked, h.marks, h.tgt, fun c => (h.obj c).2⟩
    have hξ := G.T.vec_mem hyO.1.1 (w := w) hy.symm
    have hξ' : ∀ c : G.Ix, G.F.res _ (G.pr_ne c) 0 (G.T.vec w) ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, h'.hq c⟩ := fun c =>
      let ⟨P⟩ := h.near.nonempty_pieceIso h.mem _ (G.pr_ne c)
      (P.exists_formOf G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData _ hξ).choose
    have e0 : Building.Forms.up _ (G.T.form y ⟨w, hy.symm⟩) = G.K.formOf (G.T.pt y) (G.T.vec w) hξ := G.T.up_form hyO.1.1 ⟨w, hy.symm⟩
    have e1 : pullΛ R Λ w = Λ (formClass (G.T.bld y) (G.K.formOf (G.T.pt y) (G.T.vec w) hξ)) := (pullΛ_form hyO.1.1 Λ ⟨w, hy.symm⟩).trans (congrArg (fun e => Λ (formClass (G.T.bld y) e)) e0)
    refine (e1.trans (hΛ y hyO.2 hyO.1.1 h' _ hξ hξ')).trans ?_
    have e2 : ∀ c, Λc c (formClass _ ((G.K' _ (G.pr_ne c)).formOf ⟨_, h'.hq c⟩ _ (hξ' c))) = ∑ i, if G.F.res _ (G.pr_ne c) 0 (G.T.vec w) = G.vecAt c (s c i) (G.T.pt y).1 then σ c i else 0 := fun c => by
      refine ((G.Tc c).eval_formClass_secForm (q3 c) (q4 c) (h.hq c) (h.tgt c) (h.obj c) _).trans (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
      have e4 := vecAt_mem_of (G := G) c (h.hq c) (h.tgt c) (h.obj c) (q3 c) ((q4 c).2.1 i).1
      have e3 : (G.Tc c).secForm (s c i) (G.q c (G.T.pt y).1) (h.hq c) = (G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ e4 := (G.Tc c).wForm_eq e4
      rw [e3]
      exact ⟨fun h5 => (G.K' _ (G.pr_ne c)).formOf_inj h5, fun h5 => by congr 1⟩
    have e5 : (∏ c, Λc c (formClass _ ((G.K' _ (G.pr_ne c)).formOf ⟨_, h'.hq c⟩ _ (hξ' c)))) = ∑ i : ∀ c, Fin (k c), if ∀ c, G.F.res _ (G.pr_ne c) 0 (G.T.vec w) = G.vecAt c (s c (i c)) (G.T.pt y).1 then ∏ c, σ c (i c) else 0 := by
      rw [Finset.prod_congr rfl fun c _ => e2 c, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h9 : ∀ c, G.F.res _ (G.pr_ne c) 0 (G.T.vec w) = G.vecAt c (s c (i c)) (G.T.pt y).1
      · rw [if_pos h9]
        exact Finset.prod_congr rfl fun c _ => if_pos (h9 c)
      · rw [if_neg h9]
        push Not at h9
        obtain ⟨c, hc⟩ := h9
        exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
    have e6 : ∀ i : ∀ c, Fin (k c), w = G.T.ofVec (G.sec fun c => s c (i c)) y ↔ (G.F.res {G.c₀} (singleton_nonempty _) 0 (G.T.vec w) = 0 ∧ ∀ c, G.F.res _ (G.pr_ne c) 0 (G.T.vec w) = G.vecAt c (s c (i c)) (G.T.pt y).1) := fun i => by
      refine Iff.trans ?_ (h.eq_sec_iff q3 (q5 i) (hz y hyO h i) (G.T.vec w)).symm
      have e7 := hform y hyO i ⟨_, hP i y⟩ rfl
      constructor
      · intro h5
        refine G.K.formOf_inj (h := hξ) (h' := h.sec_mem q3 (q5 i)) (e0.symm.trans (Eq.trans ?_ e7))
        rw [show (⟨w, hy.symm⟩ : R.S.A.P ⁻¹' {y}) = ⟨_, hP i y⟩ from Subtype.ext h5]
      · intro h5
        refine congrArg Subtype.val (ChartTriv.form_injective G.T hyO.1.1 (a₁ := ⟨w, hy.symm⟩) (a₂ := ⟨_, hP i y⟩) (congrArg ULift.down (e0.trans (Eq.trans ?_ e7.symm))))
        congr 1
    refine Eq.trans ?_ (Equiv.sum_comp ε.symm fun i : ∀ c, Fin (k c) => if w = G.T.ofVec (G.sec fun c => s c (i c)) y then ∏ c, σ c (i c) else 0).symm
    by_cases h8 : G.F.res {G.c₀} (singleton_nonempty _) 0 (G.T.vec w) = 0
    · rw [if_pos h8, e5]
      exact Finset.sum_congr rfl fun i _ => if_congr (((e6 i).trans (and_iff_right h8)).symm) rfl rfl
    · rw [if_neg h8]
      exact (Finset.sum_eq_zero fun i _ => if_neg fun h9 => h8 ((e6 i).1 h9).1).symm
  · by_contra hne
    obtain ⟨c, z, a1, a2, a3, a4⟩ := hsupp y hy i w hw ζ hne
    exact a4 (Or.inr (hdisc c (by linarith) (hζ _ a1 a2)))
  · have h := hgood y hy
    have h' := hgood y' hy'
    intro e he ζ v
    have e1 := hform y hy i w hw
    have e2 := hform y' hy' i w' hw'
    obtain ⟨y₀, hy₀, hζ⟩ := ChartData.exists_pr (X := G.D.chart G.S) (G.T.pt y).1 ζ
    refine (congrArg (fun f : (G.T.bld y').Forms => f.eval (e.φ ζ) (e.D ζ v)) e2).trans (Eq.trans ?_ (congrArg (fun f : (G.T.bld y).Forms => f.eval ζ v) e1).symm)
    have h0 : (e.φ ζ).1 = ζ.1 := by rw [← hζ]; exact congrArg Sigma.fst (he y₀ hy₀)
    by_cases h1 : ζ.1 = G.c₀
    · exact (h'.eval_sec_sphere q3 (q5 i) (hz y' hy' h' i) (h0.trans h1) _).trans (h.eval_sec_sphere q3 (q5 i) (hz y hy h i) h1 v).symm
    · obtain ⟨c, hc⟩ : ∃ c : G.Ix, ζ.1 = c.1 := ⟨⟨ζ.1, h1⟩, rfl⟩
      obtain ⟨P⟩ := h.near.nonempty_pieceIso h.mem _ (G.pr_ne c)
      obtain ⟨P'⟩ := h'.near.nonempty_pieceIso h'.mem _ (G.pr_ne c)
      obtain ⟨ζ', rfl⟩ := exists_inc P (ζ := ζ) (Or.inl hc)
      have h2 := (P.agreesOff P' G.top ha).mono (hdisc c (by linarith))
      have h3 := o9 c (i c) _ _ (h.hq c) (h'.hq c) (h.tgt c) (h.obj c).1.1 (h'.tgt c) (h'.obj c).1.1 h2
      obtain ⟨ε₁, h4, h5⟩ := P.exists_iso P' ha.1 e he
      obtain ⟨u, rfl⟩ := P.exists_tm_inc ζ' v
      refine Eq.trans ?_ (h.eval_sec q3 (q5 i) (hz y hy h i) c P ζ' u)
      refine Eq.trans ?_ (h3 ε₁ h5 ζ' u)
      refine Eq.trans ?_ (h'.eval_sec q3 (q5 i) (hz y' hy' h' i) c P' (ε₁.φ ζ') (ε₁.D ζ' u)).symm
      rw [show tm _ _ P'.inc (ε₁.φ ζ') (ε₁.D ζ' u) = e.D (P.inc ζ') (tm _ _ P.inc ζ' u) from D_transfer h4 ζ' u, h4]
  · by_contra hne
    obtain ⟨c, z, a1, a2, a3, a4⟩ := hsupp y hy i w hw ζ hne
    exact a4 (Or.inl (hW'e c z a3 (hζ _ a1 a2)))

end BlockCharts

end SFT
