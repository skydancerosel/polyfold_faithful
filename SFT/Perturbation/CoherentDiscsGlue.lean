import SFT.Perturbation.CoherentDiscsUnique
import SFT.Perturbation.EndBlindCutoffDisc
import SFT.Perturbation.GermGluing
import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.DecompositionUnique

/-!
# Gluing of coherent fields of discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C5.

* `AgreeAt d₁ d₂ α`: the fields `d₁`, `d₂` give the same coordinates at the free punctures of `α`.
* `IsCoherentAt.congr`: the coherence near `p` depends only on the field near `p`.
* **`exists_glue_discFields`**: let `𝒮` be a compact set of points of buildings. If near every building of `𝒮` there is a field of discs with a property `C` at the nearby buildings of `𝒮`, and if fields with this property at `q` agree near `q`, then there is one field of discs on a neighbourhood of `𝒮` which agrees near every
  building `p` of `𝒮` with a field which has the property at `p`.
* `CoherentDiscsNear`, a statement: near every product of solutions `p` there is a field of discs which is coherent near all products of solutions near `p`.
* **`coherentDiscsExist_of_near`**: this and the uniqueness of the decompositions, with the names of the ends, give the coherent fields of discs `CoherentDiscsExist`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Fields which agree at the free punctures -/

/-- The fields `d₁`, `d₂` give the same coordinates at the free punctures of `α`. -/
def AgreeAt (d₁ d₂ : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) : Prop := ∀ ζ ∈ α.data.neg ∪ α.data.pos, d₁ α ζ = d₂ α ζ

theorem AgreeAt.symm {d₁ d₂ : DiscFam δ} {α : Building H 3 (δ.δ 0).δ} (h : AgreeAt d₁ d₂ α) : AgreeAt d₂ d₁ α := fun ζ hζ => (h ζ hζ).symm

theorem AgreeAt.trans {d₁ d₂ d₃ : DiscFam δ} {α : Building H 3 (δ.δ 0).δ} (h : AgreeAt d₁ d₂ α) (h' : AgreeAt d₂ d₃ α) : AgreeAt d₁ d₃ α := fun ζ hζ => (h ζ hζ).trans (h' ζ hζ)

theorem AgreeAt.iso {W₁ W₂ : Set (Building H 3 (δ.δ 0).δ)} {d₁ d₂ : DiscFam δ} (h₁ : Natural W₁ d₁) (h₂ : Natural W₂ d₂) {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (hβ₁ : β ∈ W₁) (hβ₂ : β ∈ W₂) (h : AgreeAt d₁ d₂ α) : AgreeAt d₁ d₂ β := fun ζ hζ => by
  rw [← h₁ _ _ f.symm hβ₁ ζ hζ, ← h₂ _ _ f.symm hβ₂ ζ hζ, h _ ((f.symm.mem_free ζ).2 hζ)]

/-- The local form depends only on the values near `p₀` at the free punctures. -/
theorem Perturbation.HasDiscForm.congr_near {X : ChartData δ} {p₀ : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {d d' : DiscFam δ} (h : HasDiscForm X p₀ hz d) (he : ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, AgreeAt d' d (X.glued p hp)) : HasDiscForm X p₀ hz d' := by
  obtain ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, ?_⟩
  filter_upwards [a6, he] with p b1 b2 hp
  obtain ⟨k, k1, k2⟩ := b1 hp
  exact ⟨k, (b2 hp _ (by rw [free_glued]; exact mem_image_of_mem _ hz)).trans k1, k2⟩

section Coherent

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-- **The coherence near `p` depends only on the field near `p`.** -/
theorem IsCoherentAt.congr {ρ : EndStraightening H} {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {W₁ W₂ : Set (Building H 3 (δ.δ 0).δ)} {d₁ d₂ : DiscFam δ} (h₁ : IsDiscField W₁ d₁) (hW₁ : p ∈ W₁) (h₂ : IsDiscField W₂ d₂) (hW₂ : p ∈ W₂)
    (he : ∀ X : ChartData δ, X.IsFull → Nonempty (Building.Iso p (X.glued X.center X.center_mem)) → ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, AgreeAt d₁ d₂ (X.glued x hx)) (h : IsCoherentAt ρ p db d₁) : IsCoherentAt ρ p db d₂ := by
  intro X Xb Φ Φb hX hXb
  filter_upwards [h X Xb Φ Φb hX hXb] with σ hσ U hU 𝒩
  filter_upwards [hσ U hU 𝒩] with L hL
  filter_upwards [hL, he X hX ⟨Φ⟩, h₁.near X (h₁.invariant _ _ ⟨Φ⟩ hW₁), h₂.near X (h₂.invariant _ _ ⟨Φ⟩ hW₂)] with x b1 b2 b3 b4 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, hU', D, hD, hN, hG, hc⟩ := b1 hx
  have h3 : AgreeAt d₁ d₂ α := (b2 hx).iso h₁.natural h₂.natural Ψ₀.symm (h₁.invariant _ _ ⟨Ψ₀.symm⟩ (b3 hx)) (h₂.invariant _ _ ⟨Ψ₀.symm⟩ (b4 hx))
  refine ⟨α, Ψ₀, q, hq, β, Ψ, hU', D, hD, hN, fun b ζ hζ hA hfree => ?_, fun y hy ht => h3 y hy ▸ hc y hy ht⟩
  obtain ⟨k, k', k1, k2, k3⟩ := hG b ζ hζ hA hfree
  exact ⟨k, k', k1, (h3 _ hfree).symm.trans k2, k3⟩

end Coherent

/-! ## 2. Neighbourhoods of the points of the buildings -/

variable [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A property of the buildings which holds near the centre of every chart at `α`** holds for all buildings near the point of `α`. -/
theorem eventually_buildings {P : Building H 3 (δ.δ 0).δ → Prop} {α : Building H 3 (δ.δ 0).δ} (hP : ∀ᶠ z in 𝓝 (orb a α), ∀ β γ, orb a β = z → Nonempty (Building.Iso β γ) → P β → P γ)
    (h : ∀ X : ChartData δ, X.IsFull → Nonempty (Building.Iso α (X.glued X.center X.center_mem)) → ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, P (X.glued p hp)) : ∀ᶠ z in 𝓝 (orb a α), ∀ β, orb a β = z → P β := by
  obtain ⟨y, T, hy, hT⟩ := exists_triv_center a α
  have h0 : Nonempty (Building.Iso α (T.i.X.glued T.i.X.center T.i.X.center_mem)) := by
    have h := (hy.π_eq_iff (T.rep T.mem)).1 rfl
    rw [hT] at h; exact h
  have h1 : ∀ᶠ p in 𝓝 (T.ψ y), P (T.i.X.glued p.down.1 p.down.2) := by
    rw [hT]; exact eventually_space (P := fun p => P (T.i.X.glued p.down.1 p.down.2)).2 (h T.i.X T.i.full h0)
  have h2 : ContinuousAt T.ψ y := T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem)
  have h3 : ∀ᶠ z in 𝓝 (orb a α), ∃ β, orb a β = z ∧ P β := by
    rw [hy.orb_eq, ← (show IsOpenMap a.S.A.X.π from fun s hs => a.S.A.X.proposition_7_1_8 s hs).map_nhds_eq a.S.A.X.continuous_π.continuousAt, eventually_map]
    filter_upwards [h2.eventually h1, T.iso.base.isOpen_source.mem_nhds T.mem] with z a1 a2
    exact ⟨_, (T.rep a2).orb_eq, a1⟩
  filter_upwards [hP, h3] with z h3 ⟨γ, h4, h5⟩ β hβ
  exact h3 γ β h4 (orb_eq_iff.1 (h4.trans hβ.symm)) h5

/-- Near the point of a building in two open sets of buildings, natural fields which agree near the centres of the charts agree. -/
theorem eventually_agree {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set (Building H 3 (δ.δ 0).δ)} {d₁ d₂ : DiscFam δ} (h₁ : IsDiscField W₁ d₁) (hW₁ : α ∈ W₁) (h₂ : IsDiscField W₂ d₂) (hW₂ : α ∈ W₂)
    (h : ∀ X : ChartData δ, X.IsFull → Nonempty (Building.Iso α (X.glued X.center X.center_mem)) → ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, AgreeAt d₁ d₂ (X.glued x hx)) : ∀ᶠ z in 𝓝 (orb a α), ∀ β, orb a β = z → AgreeAt d₁ d₂ β := by
  refine eventually_buildings a ?_ h
  filter_upwards [(isOpen_image_orb (a := a) h₁.toIsLevelOpen).mem_nhds (mem_image_of_mem _ hW₁), (isOpen_image_orb (a := a) h₂.toIsLevelOpen).mem_nhds (mem_image_of_mem _ hW₂)] with z a1 a2 β γ hz ⟨f⟩ hP
  subst hz
  exact hP.iso h₁.natural h₂.natural f (h₁.invariant _ _ ⟨f⟩ ((mem_image_orb_iff h₁.invariant).1 a1)) (h₂.invariant _ _ ⟨f⟩ ((mem_image_orb_iff h₂.invariant).1 a2))

/-! ## 3. Gluing -/

/-- The coordinates at the free punctures of all buildings over the object `y`. -/
def FreeDiscs (y : a.S.A.Obj) : Type 1 := ∀ α : {α : Building H 3 (δ.δ 0).δ // orb a α = a.S.A.X.π y}, ∀ ζ : {ζ // ζ ∈ α.1.data.neg ∪ α.1.data.pos}, Perturbation.DiscAt α.1.dom ζ.1

/-- **Gluing of fields of discs.** Let `𝒮` be a compact set of points, and let `C q d` be a property of a field of discs `d` at a building `q`. If near every building `p` of `𝒮` there is a field of discs which has the property at all buildings of `𝒮` near `p`, and if two fields of discs with the property at `q` agree near `q`, then
there is one field of discs on a neighbourhood of `𝒮` which agrees near every building `p` of `𝒮` with a field which has the property at `p`. -/
theorem exists_glue_discFields {𝒮 : Set a.S.A.X.OrbitSpace} (h𝒮 : IsCompact 𝒮) (C : Building H 3 (δ.δ 0).δ → DiscFam δ → Prop)
    (hex : ∀ p, orb a p ∈ 𝒮 → ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField W d ∧ p ∈ W ∧ ∀ q ∈ W, orb a q ∈ 𝒮 → C q d)
    (huniq : ∀ q, orb a q ∈ 𝒮 → ∀ (W₁ W₂ : Set (Building H 3 (δ.δ 0).δ)) (d₁ d₂ : DiscFam δ), IsDiscField W₁ d₁ → q ∈ W₁ → IsDiscField W₂ d₂ → q ∈ W₂ → C q d₁ → C q d₂ → ∀ X : ChartData δ, X.IsFull → Nonempty (Building.Iso q (X.glued X.center X.center_mem)) →
      ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, AgreeAt d₁ d₂ (X.glued x hx)) :
    ∃ (V : Set (Building H 3 (δ.δ 0).δ)) (d₀ : DiscFam δ), IsDiscField V d₀ ∧ ∀ p, orb a p ∈ 𝒮 → p ∈ V ∧ ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField W d ∧ p ∈ W ∧ C p d ∧
      ∀ X : ChartData δ, X.IsFull → Nonempty (Building.Iso p (X.glued X.center X.center_mem)) → ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, AgreeAt d d₀ (X.glued x hx) := by
  classical
  let K : Set a.S.A.Obj := a.S.A.X.π ⁻¹' 𝒮
  have hK : a.S.A.X.π '' K = 𝒮 := image_preimage_eq _ a.S.A.X.surjective_π
  choose α hα using exists_building (a := a)
  have hα' : ∀ y, orb a (α y) = a.S.A.X.π y := fun y => (hα y).orb_eq
  choose W d hd hpW hC using fun p : K => hex (α p) (by rw [hα']; exact p.2)
  have hπ : ∀ φ, a.S.A.X.π (a.S.A.X.tgt φ) = a.S.A.X.π (a.S.A.X.src φ) := fun φ => (a.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩).symm
  have hop : IsOpenMap a.S.A.X.π := fun s hs => a.S.A.X.proposition_7_1_8 s hs
  have : ∀ y, Nonempty (FreeDiscs a y) := fun y => ⟨fun _ _ => Classical.arbitrary _⟩
  let act : ∀ φ, FreeDiscs a (a.S.A.X.src φ) → FreeDiscs a (a.S.A.X.tgt φ) := fun φ s β ζ => s ⟨β.1, β.2.trans (hπ φ)⟩ ζ
  let g : K → ∀ y, FreeDiscs a y := fun p _ β ζ => d p β.1 ζ.1
  have hWo : ∀ p, IsOpen (a.S.A.X.π ⁻¹' (orb a '' W p)) := fun p => (isOpen_image_orb (hd p).toIsLevelOpen).preimage a.S.A.X.continuous_π
  obtain ⟨V₀, v1, v2, v3, G, g1, g2, g3⟩ := exists_glue_germs a.S.A.X act (K := K) (by rwa [hK]) (fun p => a.S.A.X.π ⁻¹' (orb a '' W p)) hWo (fun p => a.S.A.X.isSaturated_iff.2 fun φ h => by
      change a.S.A.X.π _ ∈ orb a '' W p; rw [hπ]; exact h) (fun p => ⟨α p, hpW p, hα' p⟩) g (fun _ _ _ => rfl) fun p q hq => by
    have hq' : α q ∈ W p := (mem_image_orb_iff (hd p).invariant).1 (by rw [hα']; exact hq)
    have hS : orb a (α q) ∈ 𝒮 := by rw [hα']; exact q.2
    have h1 := eventually_agree a (hd p) hq' (hd q) (hpW q) (huniq _ hS _ _ _ _ (hd p) hq' (hd q) (hpW q) (hC p _ hq' hS) (hC q _ (hpW q) hS))
    rw [hα'] at h1
    filter_upwards [a.S.A.X.continuous_π.continuousAt.eventually h1] with y hy
    exact funext fun β => funext fun ζ => hy β.1 β.2 ζ.1 ζ.2
  let d₀ : DiscFam δ := fun β ζ => if h : ζ ∈ β.data.neg ∪ β.data.pos then G (exists_obj a β).choose ⟨β, rfl⟩ ⟨ζ, h⟩ else Classical.arbitrary _
  have e1 : ∀ y ∈ V₀, ∀ β (hβ : orb a β = a.S.A.X.π y) ζ (h : ζ ∈ β.data.neg ∪ β.data.pos), d₀ β ζ = G y ⟨β, hβ⟩ ⟨ζ, h⟩ := fun y hy β hβ ζ h => by
    have h1 : d₀ β ζ = G (exists_obj a β).choose ⟨β, rfl⟩ ⟨ζ, h⟩ := dif_pos h
    rw [h1]
    have key : ∀ y', a.S.A.X.π y = a.S.A.X.π y' → ∀ h' : orb a β = a.S.A.X.π y', G y' ⟨β, h'⟩ ⟨ζ, h⟩ = G y ⟨β, hβ⟩ ⟨ζ, h⟩ := fun y' hy' h' => by
      obtain ⟨φ, rfl, rfl⟩ := a.S.A.X.π_eq_π_iff.1 hy'
      rw [g1 φ hy]
    exact key _ hβ.symm rfl
  have e2 : ∀ y ∈ V₀, ∀ p, (∀ᶠ y' in 𝓝 y, G y' = g p y') → ∀ᶠ z in 𝓝 (a.S.A.X.π y), ∀ β, orb a β = z → AgreeAt (d p) d₀ β := fun y hy p h => by
    rw [← hop.map_nhds_eq a.S.A.X.continuous_π.continuousAt, eventually_map]
    filter_upwards [h, v1.mem_nhds hy] with y' h1 h2 β hβ ζ hζ
    rw [e1 y' h2 β hβ ζ hζ, h1]
  have hV := isLevelOpen_preimage_orb (hop _ v1)
  have e3 : ∀ β, orb a β ∈ a.S.A.X.π '' V₀ → ∃ p, β ∈ W p ∧ ∀ᶠ z in 𝓝 (orb a β), ∀ γ, orb a γ = z → AgreeAt (d p) d₀ γ := fun β ⟨y, hy, h1⟩ => by
    obtain ⟨p, h2, h3⟩ := g2 y hy
    exact ⟨p, (mem_image_orb_iff (hd p).invariant).1 (by rw [← h1]; exact h2), h1 ▸ e2 y hy p h3⟩
  refine ⟨orb a ⁻¹' (a.S.A.X.π '' V₀), d₀, ⟨hV, fun β γ Φ hβ ζ hζ => ?_, fun X hX z hz => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨p, h1, h2⟩ := e3 β hβ
    rw [← h2.self_of_nhds β rfl ζ hζ, ← h2.self_of_nhds γ (orb_eq_iff.2 ⟨Φ.symm⟩) _ ((Φ.mem_free ζ).2 hζ)]
    exact (hd p).natural β γ Φ h1 ζ hζ
  · obtain ⟨p, h1, h2⟩ := e3 _ hX
    exact ((hd p).form X h1 z hz).congr_near ((eventually_orb a h2).mono fun x h hx => (h hx _ rfl).symm)
  · obtain ⟨y, hy⟩ := a.S.A.X.surjective_π (orb a p)
    have hyK : y ∈ K := by change a.S.A.X.π y ∈ 𝒮; rw [hy]; exact hp
    have h1 : p ∈ W ⟨y, hyK⟩ := (hd ⟨y, hyK⟩).invariant _ _ (orb_eq_iff (a := a).1 ((hα' y).trans hy)) (hpW ⟨y, hyK⟩)
    refine ⟨⟨y, v3 hyK, hy⟩, W ⟨y, hyK⟩, d ⟨y, hyK⟩, hd _, h1, hC _ p h1 hp, fun X _ ⟨Φ⟩ => ?_⟩
    have h2 := e2 y (v3 hyK) ⟨y, hyK⟩ (g3 ⟨y, hyK⟩)
    rw [hy, orb_eq_iff.2 ⟨Φ⟩] at h2
    exact (eventually_orb a h2).mono fun x h hx => h hx _ rfl

/-! ## 4. Coherent fields near all products of solutions -/

/-- The point of a building in the space of the buildings. -/
theorem γ_orb (R : CRRep δ) (α : Building H 3 (δ.δ 0).δ) : R.S.γ (orb R α) = buildingClass δ α := by
  obtain ⟨y, hy⟩ := exists_obj R α
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  rw [hy.orb_eq, buildingClass_eq.2 ((hy.π_eq_iff (T.rep T.mem)).1 rfl)]
  exact (buildingClass_bld T T.mem).symm

/-- **Coherent fields of discs near one product of solutions**, a statement: for a connected class `a` there is near every product of solutions `p` a field of discs which is coherent near all products of solutions near `p`, `p` included. -/
def CoherentDiscsNear (δ : WeightSequence J) (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → DataKeys.free (δ := δ) a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField W d ∧ p ∈ W ∧ ∀ q ∈ W, ∀ t : ℝ, (buildingClass δ q, t) ∈ prodSols 𝒟 a → IsCoherent stdRho 𝒟 a q d

/-- **Coherent fields of discs** (D1.C5) exist, if they exist near every product of solutions and if the decompositions near the identity are unique, with the names of the ends. -/
theorem coherentDiscsExist_of_near {K : Type} [DataKeys δ K] {R : CRRep δ}
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
    (hN : CoherentDiscsNear δ K R) : CoherentDiscsExist K R := by
  intro hc 𝒟 a h𝒟 ha K₀ hK hKa hsK hKs
  let K' : Set R.S.A.X.OrbitSpace := R.S.γ ⁻¹' K₀
  have hK' : IsCompact K' := R.S.γ.isCompact_preimage.2 hK
  have hmem : ∀ α, orb R α ∈ K' ↔ buildingClass δ α ∈ K₀ := fun α => by change R.S.γ (orb R α) ∈ K₀ ↔ _; rw [γ_orb]; exact Iff.rfl
  let 𝒮 : Set R.S.A.X.OrbitSpace := K' ∩ ifacePts R
  have hS : ∀ α, orb R α ∈ 𝒮 ↔ ∃ t : ℝ, (buildingClass δ α, t) ∈ prodSols 𝒟 a := fun α => by
    constructor
    · rintro ⟨h1, h2⟩
      exact hKs α ((hmem α).1 h1) (orb_mem_ifacePts.1 h2)
    · rintro ⟨t, h⟩
      exact ⟨(hmem α).2 (hsK ⟨_, h, rfl⟩), orb_mem_ifacePts.2 ((mem_prodSols.1 h).2.1 ha)⟩
  obtain ⟨V₀, d₀, hd₀, h1⟩ := exists_glue_discFields R (hK'.inter_right (isClosed_ifacePts R)) (fun q d => IsCoherent stdRho 𝒟 a q d) (fun p hp => by
    obtain ⟨t, ht⟩ := (hS p).1 hp
    obtain ⟨W, d, w1, w2, w3⟩ := hN hc 𝒟 a h𝒟 ha p t ht
    exact ⟨W, d, w1, w2, fun q hq hqS => let ⟨t', ht'⟩ := (hS q).1 hqS; w3 q hq t' ht'⟩) fun q hq W₁ W₂ d₁ d₂ a1 a2 a3 a4 a5 a6 X hX ⟨Φ⟩ => by
      obtain ⟨t, ht⟩ := (hS q).1 hq
      obtain ⟨b1, b2, -, b3⟩ := mem_prodSols.1 ht
      letI := DataKeys.part a q
      have b4 : ∀ b, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key a q b) := fun b hb => by
        have h5 := b3 b
        rw [h𝒟.1 _ hb, ClassData.sols_empty] at h5; exact h5
      have b5 : ∀ b, ∃ V, IsDiscField V (𝒟 (DataKeys.key a q b)).d ∧ q.piece b ∈ V := fun b => by
        obtain ⟨V, v1, v2⟩ := (h𝒟.2 _ (b4 b) (DataKeys.key_lt' hc b1 b2 b4 b)).disc (DataKeys.free_key a q b1 b)
        exact ⟨V, v1, v2 _ ⟨_, b3 b, rfl⟩⟩
      choose V v1 v2 using b5
      exact IsCoherentAt.eventually_eq v1 v2 (hU q _ V v1 v2) a1 a2 a3 a4 a5 a6 X hX Φ
  obtain ⟨V, d, v1, v2, v3, O, o1, o2, o3⟩ := exists_isDiscField_extend R hK' hd₀ fun α hα h0 => (h1 α ⟨hα, orb_mem_ifacePts.2 h0⟩).1
  refine ⟨orb R ⁻¹' V, d, v3, fun α hα => v2 ((hmem α).2 hα), fun p t hp => ?_⟩
  have hpS := (hS p).2 ⟨t, hp⟩
  obtain ⟨p1, W, d₁, w1, w2, w3, w4⟩ := h1 p hpS
  letI := DataKeys.part a p
  refine IsCoherentAt.congr w1 w2 v3 (v2 hpS.1) (fun X hX ⟨Φ⟩ => ?_) w3
  have h2 : ∀ᶠ z in 𝓝 (orb R (X.glued X.center X.center_mem)), z ∈ O ∩ V := by
    rw [← orb_eq_iff.2 ⟨Φ⟩]; exact (o1.inter v1).mem_nhds ⟨o2 hpS, v2 hpS.1⟩
  filter_upwards [w4 X hX ⟨Φ⟩, eventually_orb R h2] with x c1 c2 hx ζ hζ
  rw [c1 hx ζ hζ, o3 _ (c2 hx)]

end SFT
