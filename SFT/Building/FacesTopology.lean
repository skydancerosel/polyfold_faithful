import Polyfold.Chapter2.TameBoundary

/-!
# Faces which are distinguished by a locally constant function

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.12; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.5.10, 11.1.3, 17.3.7.

Let `d : Z → ℕ` be a function on a topological space. A face is the closure of a connected component of `{d = 1}` (`Polyfold.TameBoundary.IsFaceIn d univ`). Let `f : X → Z` be continuous and open, `x ∈ X`, and let
`{d ∘ f = 1}` have `d(f(x))` local pieces at `x` (`LocalPieces`; this holds if `X` is a tame M-polyfold with the degeneracy index `d ∘ f`).

* `facesThrough_eq_range`: the faces through `f(x)` are the closures of the components of `{d = 1}` which contain the images of the local pieces; so there are at most `d(f(x))` of them.
* **`exists_faces`**: let `I` be a function on `Z` which is locally constant on `{d = 1}`, and let `N = d(f(x))` different values `J_0, …, J_{N-1}` of `I` occur at points of `{d = 1}` arbitrarily near `x`. Then exactly
  `N` faces `θ_0, …, θ_{N-1}` contain `f(x)`, and `I = J_m` on `θ_m ∩ {d = 1}`.
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold.TameBoundary

namespace SFT

variable {X Z T : Type*} [TopologicalSpace X] [TopologicalSpace Z] {d : Z → ℕ} {f : X → Z}

/-- A function which is locally constant on `{d = 1}` is constant on the closure in `{d = 1}` of each component. -/
theorem eq_of_mem_closure_component {I : Z → T} (hI : ∀ w, d w = 1 → ∀ᶠ w' in 𝓝 w, d w' = 1 → I w' = I w) {z w : Z} (hz : d z = 1)
    (hw : w ∈ closure (connectedComponentIn {w | d w = 1} z)) (h1 : d w = 1) : I w = I z := by
  have key : ∀ w' ∈ connectedComponentIn {w | d w = 1} z, I w' = I z := by
    have h2 : IsLocallyConstant fun w' : {w | d w = 1} => I w'.1 := (IsLocallyConstant.iff_eventually_eq _).2 fun w' =>
      ((continuous_subtype_val.tendsto w').eventually (hI w'.1 w'.2)).mono fun y hy => hy y.2
    intro w' hw'
    rw [connectedComponentIn_eq_image (show z ∈ {w | d w = 1} from hz)] at hw'
    obtain ⟨y, hy, rfl⟩ := hw'
    exact h2.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  obtain ⟨w', h3, h4⟩ := (mem_closure_iff_frequently.1 hw).and_eventually (hI w h1) |>.exists
  have h5 : w' ∈ {w | d w = 1} := connectedComponentIn_subset _ _ h3
  exact (h4 h5).symm.trans (key w' h3)

/-- **The faces through `f(x)`** are the closures of the components which contain the images of the local pieces at `x`. -/
theorem facesThrough_eq_range (hf : Continuous f) (ho : IsOpenMap f) {x : X} (L : LocalPieces (fun y => d (f y)) x univ) :
    {θ | IsFaceIn d univ θ ∧ f x ∈ θ} = range fun i => closure (connectedComponentIn {w | d w = 1} (f (L.pt i))) := by
  have hpt : ∀ i, d (f (L.pt i)) = 1 := fun i => (L.piece_subset i (L.pt_mem i)).2
  have himg : ∀ i, f '' L.piece i ⊆ connectedComponentIn {w | d w = 1} (f (L.pt i)) := fun i =>
    ((L.isPreconnected i).image f hf.continuousOn).subset_connectedComponentIn ⟨_, L.pt_mem i, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact (L.piece_subset i hy).2)
  ext θ
  constructor
  · rintro ⟨⟨p, -, hp, rfl⟩, h⟩
    simp only [faceAt, univ_inter] at h ⊢
    obtain ⟨_, ⟨b, hb, rfl⟩, h2⟩ := mem_closure_iff.1 h _ (ho _ L.isOpen_B) ⟨x, L.mem_B, rfl⟩
    have h3 : f b ∈ {w | d w = 1} := connectedComponentIn_subset _ _ h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (L.cover ⟨hb, h3⟩)
    refine ⟨i, ?_⟩
    change closure _ = closure _
    rw [connectedComponentIn_eq h2, connectedComponentIn_eq (himg i ⟨b, hi, rfl⟩)]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨f (L.pt i), mem_univ _, hpt i, by simp only [faceAt, univ_inter]⟩, closure_mono (himg i) ?_⟩
    exact image_closure_subset_closure_image hf ⟨x, L.mem_closure i, rfl⟩

/-- **The faces through `f(x)` are distinguished by the values of `I`.** If `d(f(x))` different values `J_m` of the function `I`, which is locally constant on `{d = 1}`, occur at points of `{d = 1}` arbitrarily near `x`,
then the faces through `f(x)` are `θ_0, …`, one for each `J_m`, and `I = J_m` on `θ_m ∩ {d = 1}`. -/
theorem exists_faces (hf : Continuous f) (ho : IsOpenMap f) {x : X} (L : LocalPieces (fun y => d (f y)) x univ) {I : Z → T}
    (hI : ∀ w, d w = 1 → ∀ᶠ w' in 𝓝 w, d w' = 1 → I w' = I w) {J : Fin (d (f x)) → T} (hJ : Injective J)
    (hn : ∀ m, ∀ W ∈ 𝓝 x, ∃ y ∈ W, d (f y) = 1 ∧ I (f y) = J m) :
    ∃ θ : Fin (d (f x)) → Set Z, Injective θ ∧ range θ = {θ | IsFaceIn d univ θ ∧ f x ∈ θ} ∧ ∀ m, ∀ w ∈ θ m, d w = 1 → I w = J m := by
  have hpt : ∀ i, d (f (L.pt i)) = 1 := fun i => (L.piece_subset i (L.pt_mem i)).2
  have himg : ∀ i, f '' L.piece i ⊆ connectedComponentIn {w | d w = 1} (f (L.pt i)) := fun i =>
    ((L.isPreconnected i).image f hf.continuousOn).subset_connectedComponentIn ⟨_, L.pt_mem i, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact (L.piece_subset i hy).2)
  have h1 : ∀ m, ∃ i, I (f (L.pt i)) = J m := fun m => by
    obtain ⟨y, hy, h2, h3⟩ := hn m L.B (L.isOpen_B.mem_nhds L.mem_B)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (L.cover ⟨hy, h2⟩)
    exact ⟨i, (eq_of_mem_closure_component hI (hpt i) (subset_closure (himg i ⟨y, hi, rfl⟩)) h2).symm.trans h3⟩
  choose σ hσ using h1
  have hσi : Injective σ := fun m m' h => hJ ((hσ m).symm.trans ((congrArg (fun i => I (f (L.pt i))) h).trans (hσ m')))
  have hσs : Surjective σ := Finite.surjective_of_injective hσi
  have h2 : ∀ m, ∀ w ∈ closure (connectedComponentIn {w | d w = 1} (f (L.pt (σ m)))), d w = 1 → I w = J m := fun m w hw h =>
    (eq_of_mem_closure_component hI (hpt _) hw h).trans (hσ m)
  refine ⟨fun m => closure (connectedComponentIn {w | d w = 1} (f (L.pt (σ m)))), fun m m' h => ?_, ?_, h2⟩
  · have h3 : f (L.pt (σ m)) ∈ closure (connectedComponentIn {w | d w = 1} (f (L.pt (σ m)))) := subset_closure (mem_connectedComponentIn (hpt _))
    exact hJ ((h2 m _ h3 (hpt _)).symm.trans (h2 m' _ ((show closure _ = closure _ from h) ▸ h3) (hpt _)))
  · rw [facesThrough_eq_range hf ho L]
    exact hσs.range_comp fun i => closure (connectedComponentIn {w | d w = 1} (f (L.pt i)))

/-- The number of the faces. -/
theorem encard_faces (hf : Continuous f) (ho : IsOpenMap f) {x : X} (L : LocalPieces (fun y => d (f y)) x univ) {I : Z → T}
    (hI : ∀ w, d w = 1 → ∀ᶠ w' in 𝓝 w, d w' = 1 → I w' = I w) {J : Fin (d (f x)) → T} (hJ : Injective J)
    (hn : ∀ m, ∀ W ∈ 𝓝 x, ∃ y ∈ W, d (f y) = 1 ∧ I (f y) = J m) : {θ | IsFaceIn d univ θ ∧ f x ∈ θ}.encard = d (f x) := by
  obtain ⟨θ, h1, h2, -⟩ := exists_faces hf ho L hI hJ hn
  rw [← h2]
  exact encard_range_of_injective_fin h1

end SFT
