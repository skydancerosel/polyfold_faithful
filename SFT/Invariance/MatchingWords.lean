import SFT.Hamiltonian.DecoOrder
import SFT.Hamiltonian.RigidCount

/-!
# The sign and the free ends of two decorated floors, in terms of indices

Eliashberg–Givental–Hofer, Introduction to Symplectic Field Theory (math/0010059), 1.6–1.8; Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14.

The sign `faceSign` and the orbits at the free ends of two decorated buildings which are joined by a matching depend only on the numbering of the ends, the matched pairs and the orbits.

* `Building.EndIndex`: indices for the ends of the two buildings, and the relation of the matched pairs.
* **`Building.EndIndex.faceSign_eq`**: the sign in terms of the indices.
* **`Building.EndIndex.congr`**: two decorated pairs with the same indices have the same sign and the same orbits at the free ends.
* `Building.EndIndex.map`, **`Building.Fits.map`**: isomorphisms carry indices to indices, and fitting decorations to fitting ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {v u v₁ u₁ : Building H k δ} {bp : orbits H → Q}

/-- The puncture `x` of `v` is matched with the puncture `y` of `u`. -/
def PMatching.Joins (M : PMatching v u) (x : v.dom.S) (y : u.dom.S) : Prop := ∃ z : M.dom, z.1.1 = x ∧ (M.e z).1 = y

open Classical in
/-- The pairs of a relation, in the order of a list. -/
def relPairs {S T : Type} (R : S → T → Prop) (l : List S) : List (S ⊕ T) := l.flatMap fun s => if h : ∃ t, R s t then [Sum.inr h.choose, Sum.inl s] else []

/-- **An index for the free ends of two decorated buildings**: the lists of `d`, `d'` are the images of lists of indices, and `R` is the relation of the matched pairs. -/
structure EndIndex {S T : Type} (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (f : S → v.dom.S) (g : T → u.dom.S) (R : S → T → Prop) (lP lN : List S) (lP' lN' : List T) : Prop where
  injf : Injective f
  injg : Injective g
  P : d.P = lP.map f
  N : d.N = lN.map f
  P' : d'.P = lP'.map g
  N' : d'.N = lN'.map g
  joins : ∀ s t, R s t ↔ M.Joins (f s) (g t)

variable {S T : Type} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {f : S → v.dom.S} {g : T → u.dom.S} {R : S → T → Prop} {lP lN : List S} {lP' lN' : List T}

namespace EndIndex

variable (h : EndIndex M d d' f g R lP lN lP' lN')
include h

theorem exists_right (z : M.dom) : ∃ t, g t = (M.e z).1 := by
  have h1 := (d'.memN _).2 (M.e z).2
  rw [h.N'] at h1
  obtain ⟨t, -, ht⟩ := List.mem_map.1 h1
  exact ⟨t, ht⟩

theorem exists_left (z : M.dom) : ∃ s, f s = z.1.1 := by
  have h1 := (d.memP _).2 z.1.2
  rw [h.P] at h1
  obtain ⟨s, -, hs⟩ := List.mem_map.1 h1
  exact ⟨s, hs⟩

open Classical in
theorem freePos_eq : freePos M d = (lP.filter fun s => ∀ t, ¬ R s t).map f := by
  rw [freePos, h.P, List.filter_map]
  refine congrArg _ (List.filter_congr fun s _ => ?_)
  refine decide_eq_decide.2 ⟨fun h1 t h2 => ?_, fun h1 z hz => ?_⟩
  · obtain ⟨z, hz, -⟩ := (h.joins s t).1 h2
    exact h1 z hz
  · obtain ⟨t, ht⟩ := h.exists_right z
    exact h1 t ((h.joins s t).2 ⟨z, hz, ht.symm⟩)

open Classical in
theorem freeNeg_eq : freeNeg M d' = (lN'.filter fun t => ∀ s, ¬ R s t).map g := by
  rw [freeNeg, h.N', List.filter_map]
  refine congrArg _ (List.filter_congr fun t _ => ?_)
  refine decide_eq_decide.2 ⟨fun h1 s h2 => ?_, fun h1 z hz => ?_⟩
  · obtain ⟨z, -, hz⟩ := (h.joins s t).1 h2
    exact h1 z hz
  · obtain ⟨s, hs⟩ := h.exists_left z
    exact h1 s ((h.joins s t).2 ⟨z, hs.symm, hz⟩)

theorem pairList_eq : pairList M d = (relPairs R lP).map (Sum.map f g) := by
  classical
  rw [pairList, relPairs, h.P, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  by_cases h1 : ∃ z : M.dom, z.1.1 = f s
  · obtain ⟨t, ht⟩ := h.exists_right h1.choose
    have h2 : ∃ t, R s t := ⟨t, (h.joins s t).2 ⟨h1.choose, h1.choose_spec, ht.symm⟩⟩
    obtain ⟨z, hz, hz'⟩ := (h.joins s h2.choose).1 h2.choose_spec
    obtain rfl : z = h1.choose := Subtype.ext (Subtype.ext (hz.trans h1.choose_spec.symm))
    rw [dif_pos h1, dif_pos h2]
    simp only [List.map_cons, List.map_nil, Sum.map_inr, Sum.map_inl]
    rw [hz']
  · have h2 : ¬ ∃ t, R s t := fun ⟨t, ht⟩ => h1 (((h.joins s t).1 ht).imp fun _ h => h.1)
    rw [dif_neg h1, dif_neg h2]
    rfl

open Classical in
/-- **The sign in terms of the indices.** -/
theorem faceSign_eq (par : orbits H → ZMod 2) : faceSign M d d' par =
    Weyl.koszul (Sum.elim (fun s => ptPar par v (f s) = 1) fun t => ptPar par u (g t) = 1) (lP'.map Sum.inr ++ lN'.map Sum.inr ++ lP.map Sum.inl ++ lN.map Sum.inl)
      (relPairs R lP ++ lP'.map Sum.inr ++ (lP.filter fun s => ∀ t, ¬ R s t).map Sum.inl ++ (lN'.filter fun t => ∀ s, ¬ R s t).map Sum.inr ++ lN.map Sum.inl) := by
  have h1 := koszul_map (f := Sum.map f g) (Sum.map_injective.2 ⟨h.injf, h.injg⟩) (Sum.elim (fun x => ptPar par v x = 1) fun y => ptPar par u y = 1) (lP'.map Sum.inr ++ lN'.map Sum.inr ++ lP.map Sum.inl ++ lN.map Sum.inl)
    (relPairs R lP ++ lP'.map Sum.inr ++ (lP.filter fun s => ∀ t, ¬ R s t).map Sum.inl ++ (lN'.filter fun t => ∀ s, ¬ R s t).map Sum.inr ++ lN.map Sum.inl)
  rw [faceSign, h.freePos_eq, h.freeNeg_eq, h.pairList_eq, h.P, h.N, h.P', h.N']
  simp only [List.map_append, List.map_map] at h1 ⊢
  refine h1.trans (congrArg (fun o => Weyl.koszul o _ _) (funext fun x => ?_))
  rcases x with s | t <;> rfl

end EndIndex

/-- **Two decorated pairs with the same indices** have the same sign and the same orbits at the free ends. -/
theorem EndIndex.congr {M₁ : PMatching v₁ u₁} {d₁ : Deco bp v₁} {d₁' : Deco bp u₁} {f₁ : S → v₁.dom.S} {g₁ : T → u₁.dom.S} (h : EndIndex M d d' f g R lP lN lP' lN') (h₁ : EndIndex M₁ d₁ d₁' f₁ g₁ R lP lN lP' lN')
    (hf : ∀ s, v₁.data.orbit (f₁ s) = v.data.orbit (f s)) (hg : ∀ t, u₁.data.orbit (g₁ t) = u.data.orbit (g t)) :
    (∀ par, faceSign M₁ d₁ d₁' par = faceSign M d d' par) ∧ (freeNeg M₁ d₁').map u₁.data.orbit = (freeNeg M d').map u.data.orbit ∧ d₁.N.map v₁.data.orbit = d.N.map v.data.orbit ∧
      d₁'.P.map u₁.data.orbit = d'.P.map u.data.orbit ∧ (freePos M₁ d₁).map v₁.data.orbit = (freePos M d).map v.data.orbit := by
  have ef : v₁.data.orbit ∘ f₁ = v.data.orbit ∘ f := funext hf
  have eg : u₁.data.orbit ∘ g₁ = u.data.orbit ∘ g := funext hg
  refine ⟨fun par => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.faceSign_eq, h₁.faceSign_eq]
    simp only [ptPar, hf, hg]
  · rw [h.freeNeg_eq, h₁.freeNeg_eq, List.map_map, List.map_map, eg]
  · rw [h.N, h₁.N, List.map_map, List.map_map, ef]
  · rw [h.P', h₁.P', List.map_map, List.map_map, eg]
  · rw [h.freePos_eq, h₁.freePos_eq, List.map_map, List.map_map, ef]

section Iso

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {v u v₁ u₁ : Building H 3 (δ.δ 0).δ} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {f : S → v.dom.S} {g : T → u.dom.S}

/-- The index does not change under isomorphisms. -/
theorem EndIndex.map {F : Iso v v₁} {G : Iso u u₁} {M₁ : PMatching v₁ u₁} (hM : IsPMap F G M M₁) (h : EndIndex M d d' f g R lP lN lP' lN') :
    EndIndex M₁ (d.map F) (d'.map G) (fun s => F.φ.φ (f s)) (fun t => G.φ.φ (g t)) R lP lN lP' lN' where
  injf := F.φ.φ.injective.comp h.injf
  injg := G.φ.φ.injective.comp h.injg
  P := (congrArg (List.map F.φ.φ) h.P).trans List.map_map
  N := (congrArg (List.map F.φ.φ) h.N).trans List.map_map
  P' := (congrArg (List.map G.φ.φ) h.P').trans List.map_map
  N' := (congrArg (List.map G.φ.φ) h.N').trans List.map_map
  joins s t := by
    refine (h.joins s t).trans ⟨fun ⟨z, h1, h2⟩ => ?_, fun ⟨z, h1, h2⟩ => ?_⟩
    · exact ⟨⟨F.posE z.1, (hM.dom _).2 z.2⟩, congrArg F.φ.φ h1, (congrArg Subtype.val (hM.e z.1 z.2 _)).trans (congrArg G.φ.φ h2)⟩
    · obtain ⟨⟨z, hz⟩, rfl⟩ : ∃ z₀ : M.dom, z = ⟨F.posE z₀.1, (hM.dom _).2 z₀.2⟩ := by
        obtain ⟨z₀, hz₀⟩ := F.posE.surjective z.1
        exact ⟨⟨z₀, (hM.dom z₀).1 (hz₀ ▸ z.2)⟩, Subtype.ext hz₀.symm⟩
      exact ⟨⟨z, hz⟩, F.φ.φ.injective h1, G.φ.φ.injective ((congrArg Subtype.val (hM.e z hz _)).symm.trans h2)⟩

/-- Fitting decorations are carried to fitting ones. -/
theorem Fits.map {F : Iso v v₁} {G : Iso u u₁} {M₁ : PMatching v₁ u₁} (hM : IsPMap F G M M₁) (h : Fits M d d') : Fits M₁ (d.map F) (d'.map G) := by
  rintro ⟨z, hz⟩
  obtain ⟨z, rfl⟩ := F.posE.surjective z
  have hz' := (hM.dom z).1 hz
  rw [hM.angle z hz' hz, hM.e z hz' hz]
  exact ⟨_, h ⟨z, hz'⟩, Prod.ext (Deco.map_ray F d z.1).symm (Deco.map_ray G d' _).symm⟩

end Iso

end Building

end SFT
