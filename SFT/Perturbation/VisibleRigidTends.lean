import SFT.Building.NearIdentity
import SFT.Perturbation.VisibleRigidDisc

/-!
# Isomorphisms which converge to the identity off the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.3.

* `FamilySystem.map_nhds_pr`: the projection to a glued surface is a local homeomorphism; `isOpen_image_pr`, `continuousOn_pr`, `injOn_pr`: it embeds the complement of the discs.
* **`FamilySystem.tendsId_of_bwd`**: let `ψ_n` be isomorphisms of glued surfaces. If for points `v_n → v`, `v` off the discs and not in the finite set `D`, there are `u_n → v` with `ψ_n[u_n] = [v_n]`, then the `ψ_n`
  converge to the identity in the sense of `TendsId`, also at the points of `D`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {I : Type} [Finite I] {α : I → MarkedSurface L} {S : GluingSystem α} {T : FamilySystem S} {ι : Type} {𝒰 : Ultrafilter ι}

namespace FamilySystem

theorem map_nhds_pr (o : T.Par) (c : I) {p : (α c).X.S} (hp : p ∈ (S.G c).𝒟.dom (T.plumb o c)) : (𝓝 p).map (T.pr o c) = 𝓝 (T.pr o c p) := by
  have h1 : (𝓝 p).map ((S.G c).𝒟.proj (T.plumb o c)) = 𝓝 ((S.G c).𝒟.proj (T.plumb o c) p) := GluingRel.map_nhds_proj (G := (S.G c).𝒟.plumb (T.plumb o c)) hp
  have h2 : 𝓝 (T.pr o c p) = (𝓝 ((S.G c).𝒟.proj (T.plumb o c) p)).map fun q => (⟨c, q⟩ : (multi (T.member o)).S) :=
    ((IsOpenEmbedding.sigmaMk (σ := fun c => (S.G c).𝒟.Glued (T.plumb o c)) (i := c)).map_nhds_eq _).symm
  exact Filter.map_map.symm.trans ((congrArg (Filter.map _) h1).trans h2.symm)

theorem mem_dom_off (o : T.Par) (c : I) {p : (α c).X.S} (hp : p ∉ (S.G c).𝒟.union) : p ∈ (S.G c).𝒟.dom (T.plumb o c) :=
  mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)

theorem continuousOn_pr (o : T.Par) (c : I) : ContinuousOn (T.pr o c) (S.G c).𝒟.unionᶜ := fun _ hp =>
  ContinuousAt.continuousWithinAt (map_nhds_pr o c (mem_dom_off o c hp)).le

theorem injOn_pr (o : T.Par) (c : I) : InjOn (T.pr o c) (S.G c).𝒟.unionᶜ := fun _ hp _ hq h => pr_inj o hp (mem_dom_off o c hq) h

theorem isOpen_image_pr (o : T.Par) (c : I) {V : Set (α c).X.S} (hV : V ⊆ (S.G c).𝒟.unionᶜ) (ho : IsOpen V) : IsOpen (T.pr o c '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_pr o c (mem_dom_off o c (hV hp))]
  exact image_mem_map (ho.mem_nhds hp)

/-- Convergence of the preimages near a point gives convergence of the images at the point. -/
theorem exists_fwd {o o' : ι → T.Par} (ψ : ∀ n, (multi (T.member (o n))).S → (multi (T.member (o' n))).S) (hψ : ∀ n, Continuous (ψ n)) (hψi : ∀ n, Injective (ψ n)) {D : Set (Σ c, (α c).X.S)} (hD : D.Finite)
    (hb : ∀ c, ∀ p ∉ (S.G c).𝒟.union, (⟨c, p⟩ : Σ c, (α c).X.S) ∉ D → ∀ q' : ι → (α c).X.S, Tendsto q' 𝒰 (𝓝 p) →
      ∃ q : ι → (α c).X.S, Tendsto q 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, ψ n (T.pr (o n) c (q n)) = T.pr (o' n) c (q' n))
    (c : I) (p : (α c).X.S) (hp : p ∉ (S.G c).𝒟.union) (q : ι → (α c).X.S) (hq : Tendsto q 𝒰 (𝓝 p)) :
    ∃ q' : ι → (α c).X.S, Tendsto q' 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, ψ n (T.pr (o n) c (q n)) = T.pr (o' n) c (q' n) := by
  set D' : Set (α c).X.S := (fun p => (⟨c, p⟩ : Σ c, (α c).X.S)) ⁻¹' D \ {p} with hD'
  have hfin : D'.Finite := (hD.preimage (sigma_mk_injective (β := fun c => (α c).X.S)).injOn).subset sdiff_subset
  set U : Set (α c).X.S := (S.G c).𝒟.unionᶜ ∩ D'ᶜ with hU
  have h1 : U ⊆ (S.G c).𝒟.unionᶜ := inter_subset_left
  have hUo : IsOpen U := (isClosed_union (𝒟 := (S.G c).𝒟)).isOpen_compl.inter hfin.isClosed.isOpen_compl
  have hT2 : ∀ n, T2Space (multi (T.member (o' n))).S := fun n => inferInstance
  exact exists_tendsto_of_punctured (F := E2) (U := U) (p := p) (π := fun n => T.pr (o n) c) (π' := fun n => T.pr (o' n) c) (ψ := ψ) (chartAt E2 p) (fun n => (continuousOn_pr _ c).mono h1)
    (fun n => (injOn_pr _ c).mono h1) (fun n => (continuousOn_pr _ c).mono h1) (fun n => (injOn_pr _ c).mono h1) (fun n V hV ho => isOpen_image_pr _ c (hV.trans h1) ho) hψ hψi hUo
    ⟨hp, fun h => h.2 rfl⟩ (fun v hv hne w hw => hb c v hv.1 (fun h => hv.2 ⟨h, hne⟩) w hw) (mem_chart_source E2 p) hq

/-- **Convergence to the identity off a finite set gives convergence to the identity.** -/
theorem tendsId_of_bwd {o o' : ι → T.Par} (ψ : ∀ n, (multi (T.member (o n))).Iso (multi (T.member (o' n)))) {D : Set (Σ c, (α c).X.S)} (hD : D.Finite)
    (hb : ∀ c, ∀ p ∉ (S.G c).𝒟.union, (⟨c, p⟩ : Σ c, (α c).X.S) ∉ D → ∀ q' : ι → (α c).X.S, Tendsto q' 𝒰 (𝓝 p) →
      ∃ q : ι → (α c).X.S, Tendsto q 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, (ψ n).φ (T.pr (o n) c (q n)) = T.pr (o' n) c (q' n)) : TendsId 𝒰 ψ := by
  have h1 := exists_fwd (𝒰 := 𝒰) (fun n => (ψ n).φ) (fun n => (ψ n).φ.continuous) (fun n => (ψ n).φ.injective) hD hb
  refine ⟨h1, fun c p hp q' hq' => ?_⟩
  obtain ⟨q, h2, h3⟩ := exists_fwd (𝒰 := 𝒰) (o := o') (o' := o) (fun n => (ψ n).φ.symm) (fun n => (ψ n).φ.symm.continuous) (fun n => (ψ n).φ.symm.injective) hD
    (fun c p hp _ q hq => by
      obtain ⟨q', a1, a2⟩ := h1 c p hp q hq
      exact ⟨q', a1, a2.mono fun n h => (congrArg (ψ n).φ.symm h.symm).trans ((ψ n).φ.symm_apply_apply _)⟩) c p hp q' hq'
  exact ⟨q, h2, h3.mono fun n h => (congrArg (ψ n).φ h.symm).trans ((ψ n).φ.apply_symm_apply _)⟩

end FamilySystem

end SFT
