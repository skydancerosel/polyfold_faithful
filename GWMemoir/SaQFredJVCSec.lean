import GWMemoir.SaQFredJVBJoint
import GWMemoir.SaQFredJVCZero
import GWMemoir.LevelsNodesFredholm
import GWMemoir.NcJWitness

/-!
# Prop 4.12 (2) jointly in `a ≠ 0`, on the section scale `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 165–169).

`SaQFredJVBJoint.lean` proves (2) jointly in the gluing parameter on the full block scale
`blocks A δ h0 hmono`.  The memoir's domain `E^{(N)}` is the space of sections
`H^{3,δ₀}_c(S, u*TQ)`, whose tuples of local representatives form the sub-scale
`sectionSc A δ h0 hmono hS` (`secScN` for the atlases of `LevelsNodesFredholm.lean`).

* `saQJVC_secIncl`: the inclusion `sectionSc → blocks` as an sc-operator; its level-`m` map is
  the inclusion of `A_m = A ∩ (blocks)_m`, so the image of level `m` lies in level `m` of the
  section space (`saQJVC_secIncl_mem`, `saQJVC_secIncl_toBase_mem`).
* `saQJVC_restrict_isScSmooth`, `saQJVC_levelMap_restrict`: composing a map on `{a ≠ 0} ⊕ X`
  with an sc-operator that keeps `a` gives an sc-smooth map with the expected level maps.
* **`saQJVC_prop412_two_joint_sec`**: for every section atlas and every density proof `hS`,
  `(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth on
  `{a ≠ 0} ⊕ ((H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, on both halves, with level-`m`
  map `saQJV_dL … m` at `(R(a), ϑ(a))` applied to the section tuples.
* `saQJVC_prop412_LP_joint_sec`: the same for `(a, u, η) ↦ L_a(u) η` and `(a, u) ↦ P_a(u)`.
* `saQJVC_prop412_two_joint_secScN`: the statement for `secScN`.
* **`saQJVC_prop412_two_disk_sec`**, `saQJVC_prop412_P_disk_sec`: the same on the disk
  `{|a| < 1/2}`, `a = 0` included, with the extended cut-off gluings of `SaQFredJVCZero.lean`
  (`saQJVC_restrictDisk_isScSmooth`).
* `saQJVC_sectionsDense_witness`: the density hypothesis holds for an atlas at the constant map
  `0 : ℝ²` with the weights `nodeWeights`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (famDom isScDomain_famDom glLength glTwist)

noncomputable section

namespace GWMemoir

/-! ## 1. Restriction along an sc-operator that keeps the parameter -/

section Restrict

variable {X X' Y : ScBanach}

lemma saQJVC_isScDomain_ne (X : ScBanach) :
    IsScDomain ((ScBanach.const ℂ).prod X) {x : ((ScBanach.const ℂ).prod X) 0 | x.1 ≠ 0} :=
  isScDomain_famDom (X := X) (B := {a : ℂ | a ≠ 0}) isOpen_ne

/-- The sc-operator `(a, x') ↦ (a, T x')`. -/
def saQJVC_parOp (T : ScOperator X' X) :
    ScOperator ((ScBanach.const ℂ).prod X') ((ScBanach.const ℂ).prod X) where
  lvl m := (ContinuousLinearMap.id ℝ ℂ).prodMap (T m)
  incl_comm m x := by
    obtain ⟨a, y⟩ := x
    exact Prod.ext rfl (T.incl_comm m y)

/-- **Restriction**: a map sc-smooth on `{a ≠ 0} ⊕ X` stays sc-smooth after
`(a, x') ↦ (a, T x')`. -/
theorem saQJVC_restrict_isScSmooth (T : ScOperator X' X)
    {g : ((ScBanach.const ℂ).prod X) 0 → Y 0}
    (hg : IsScSmooth {x : ((ScBanach.const ℂ).prod X) 0 | x.1 ≠ 0} g) :
    IsScSmooth {x : ((ScBanach.const ℂ).prod X') 0 | x.1 ≠ 0} (g ∘ saQJVC_parOp T 0) :=
  IsScSmooth.comp (saQJVC_isScDomain_ne X') (saQJVC_isScDomain_ne X) hg
    ((saQJVC_parOp T).isScSmooth (saQJVC_isScDomain_ne X')) fun _ hx => hx

lemma saQJVC_isScDomain_disk (X : ScBanach) :
    IsScDomain ((ScBanach.const ℂ).prod X)
      {x : ((ScBanach.const ℂ).prod X) 0 | ‖x.1‖ < 1 / 2} :=
  isScDomain_famDom (X := X) (B := {a : ℂ | ‖a‖ < 1 / 2})
    (isOpen_lt continuous_norm continuous_const)

/-- **Restriction on the disk**: a map sc-smooth on `{|a| < 1/2} ⊕ X` stays sc-smooth after
`(a, x') ↦ (a, T x')`. -/
theorem saQJVC_restrictDisk_isScSmooth (T : ScOperator X' X)
    {g : ((ScBanach.const ℂ).prod X) 0 → Y 0}
    (hg : IsScSmooth {x : ((ScBanach.const ℂ).prod X) 0 | ‖x.1‖ < 1 / 2} g) :
    IsScSmooth {x : ((ScBanach.const ℂ).prod X') 0 | ‖x.1‖ < 1 / 2} (g ∘ saQJVC_parOp T 0) :=
  IsScSmooth.comp (saQJVC_isScDomain_disk X') (saQJVC_isScDomain_disk X) hg
    ((saQJVC_parOp T).isScSmooth (saQJVC_isScDomain_disk X')) fun _ hx => hx

/-- The level maps of the restriction. -/
theorem saQJVC_levelMap_restrict (T : ScOperator X' X)
    (g : ((ScBanach.const ℂ).prod X) 0 → Y 0) (m : ℕ) (x : ((ScBanach.const ℂ).prod X') m) :
    levelMap (g ∘ saQJVC_parOp T 0) m x = levelMap g m (saQJVC_parOp T m x) := by
  unfold levelMap
  rw [ScOperator.toBase_comm]
  rfl

end Restrict

/-! ## 2. The section scale inside the block scale -/

section Sec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hS : SectionsDense A δ h0 hmono)

local notation "Bk" => blocks A δ h0 hmono
local notation "SS" => sectionSc A δ h0 hmono hS

/-- **The inclusion `H^{3,δ₀}_c → blocks`** as an sc-operator (level `m`: `A_m ⊆ (blocks)_m`). -/
def saQJVC_secIncl : ScOperator SS Bk where
  lvl m := ((Bk).levelSub (sectionSpace A δ h0 hmono) m).subtypeL
  incl_comm _ _ := rfl

lemma saQJVC_secIncl_apply (m : ℕ) (x : SS m) :
    saQJVC_secIncl δ h0 hmono hS m x = x.1 := rfl

/-- The image of level `m` lies in level `m` of the section space. -/
lemma saQJVC_secIncl_mem (m : ℕ) (x : SS m) :
    saQJVC_secIncl δ h0 hmono hS m x ∈ (Bk).levelSub (sectionSpace A δ h0 hmono) m := x.2

/-- The base point of the image is a tuple of representatives of a section (in the closure). -/
lemma saQJVC_secIncl_toBase_mem (m : ℕ) (x : SS m) :
    (Bk).toBase m (saQJVC_secIncl δ h0 hmono hS m x) ∈ sectionSpace A δ h0 hmono := x.2

/-- The domain `(H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ (H^{2+m,δ_m})^{n ⊕ n}` of `DL_a`. -/
abbrev saQJVC_DDS : ScBanach := ((SS).prod SS).prod (saQJVB_GS δ h0 hmono E)

/-- The domain `H^{3,δ₀}_c ⊕ (H^{2+m,δ_m})^{n ⊕ n}` of `L_a`. -/
abbrev saQJVC_DLS : ScBanach := (SS).prod (saQJVB_GS δ h0 hmono E)

/-- `((u, û), η) ↦ ((ι u, ι û), η)`. -/
def saQJVC_inclDD : ScOperator (saQJVC_DDS δ h0 hmono hS)
    (((Bk).prod Bk).prod (saQJVB_GS δ h0 hmono E)) where
  lvl m := ((saQJVC_secIncl δ h0 hmono hS m).prodMap (saQJVC_secIncl δ h0 hmono hS m)).prodMap
    (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

/-- `(u, η) ↦ (ι u, η)`. -/
def saQJVC_inclDL : ScOperator (saQJVC_DLS δ h0 hmono hS) ((Bk).prod (saQJVB_GS δ h0 hmono E)) where
  lvl m := (saQJVC_secIncl δ h0 hmono hS m).prodMap (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

end Sec

/-! ## 3. Prop 4.12 (2) on the section scale -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)

local notation "ι" => saQJVC_secIncl δ h0 hmono hS

/-- **Prop 4.12 (2) jointly in the gluing parameter, on the section scale, both halves**: for
every section atlas and every density proof, `(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth on
`{a ≠ 0} ⊕ ((H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, and on level `m` it is
`saQJV_dL … m k (saQJV_cutX … m A (R(a)) (ϑ(a)))` at the section tuples `ι u`, `ι û`; the same
with `saQJV_cutY` on the `y` half. -/
theorem saQJVC_prop412_two_joint_sec :
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) 0 | x.1 ≠ 0}
        ((saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) m),
        levelMap ((saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) m x =
          saQJV_dL J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A (glLength x.1) (glTwist x.1))
            (ι m x.2.1.1) (ι m x.2.1.2) x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) 0 | x.1 ≠ 0}
        ((saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) m),
        levelMap ((saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) m x =
          saQJV_dL J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A (glLength x.1) (glTwist x.1))
            (ι m x.2.1.1) (ι m x.2.1.2) x.2.2) := by
  obtain ⟨⟨hX, hXl⟩, ⟨hY, hYl⟩⟩ := saQJVA_prop412_two_joint J q δ h0 hmono k A
  exact ⟨⟨saQJVC_restrict_isScSmooth _ hX, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hXl m _)⟩,
    ⟨saQJVC_restrict_isScSmooth _ hY, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hYl m _)⟩⟩

/-- **`L_a` and `P_a` jointly in the gluing parameter, on the section scale, both halves.** -/
theorem saQJVC_prop412_LP_joint_sec :
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) 0 | x.1 ≠ 0}
        ((saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) m),
        levelMap ((saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) m x =
          saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A (glLength x.1) (glTwist x.1))
            (ι m x.2.1) x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) 0 | x.1 ≠ 0}
        ((saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) m),
        levelMap ((saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) m x =
          saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A (glLength x.1) (glTwist x.1))
            (ι m x.2.1) x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) 0 | x.1 ≠ 0}
        ((saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) m),
        levelMap ((saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) m x =
          saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A (glLength x.1) (glTwist x.1))
            (ι m x.2)) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) 0 | x.1 ≠ 0}
        ((saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) m),
        levelMap ((saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) m x =
          saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A (glLength x.1) (glTwist x.1))
            (ι m x.2)) := by
  obtain ⟨⟨hLX, hLXl⟩, ⟨hLY, hLYl⟩, ⟨hPX, hPXl⟩, ⟨hPY, hPYl⟩⟩ :=
    saQJVB_prop412_LP_joint J q δ h0 hmono k A
  exact ⟨⟨saQJVC_restrict_isScSmooth _ hLX, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hLXl m _)⟩,
    ⟨saQJVC_restrict_isScSmooth _ hLY, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hLYl m _)⟩,
    ⟨saQJVC_restrict_isScSmooth _ hPX, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hPXl m _)⟩,
    ⟨saQJVC_restrict_isScSmooth _ hPY, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hPYl m _)⟩⟩

/-- **Prop 4.12 (2) on the disk `{|a| < 1/2}`, on the section scale, both halves**: with the
cut-off gluings extended across `a = 0` by the neck blocks (`SaQFredJVCZero.lean`),
`(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth on
`{|a| < 1/2} ⊕ ((H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, with level-`m` map
`saQJV_dL … m` at the section tuples `ι u`, `ι û`; for `a ≠ 0` it is the map of
`saQJVC_prop412_two_joint_sec`. -/
theorem saQJVC_prop412_two_disk_sec :
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) m),
        levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) m x =
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2.1.1) (ι m x.2.1.2) x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DDS δ h0 hmono hS)) m),
        levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDD δ h0 hmono hS) 0) m x =
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2.1.1) (ι m x.2.1.2) x.2.2) := by
  obtain ⟨⟨hX, -, -, hXl⟩, ⟨hY, -, -, hYl⟩⟩ := saQJVCZ_prop412_two_disk J q δ h0 hmono k A
  exact ⟨⟨saQJVC_restrictDisk_isScSmooth _ hX, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hXl m _)⟩,
    ⟨saQJVC_restrictDisk_isScSmooth _ hY, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hYl m _)⟩⟩

/-- **`P_a` on the disk, on the section scale, both halves**: `(a, u) ↦ P_a(u)` is sc-smooth on
`{|a| < 1/2} ⊕ H^{3,δ₀}_c`, with level-`m` map `saQJV_P … m` at `ι u`. -/
theorem saQJVC_prop412_P_disk_sec :
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) m),
        levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) m x =
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2)) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hS)) m),
        levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) m x =
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2)) := by
  obtain ⟨-, -, ⟨hX, -, hXl⟩, ⟨hY, -, hYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  exact ⟨⟨saQJVC_restrictDisk_isScSmooth _ hX, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hXl m _)⟩,
    ⟨saQJVC_restrictDisk_isScSmooth _ hY, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hYl m _)⟩⟩

end Main

/-! ## 4. The scale `secScN` and a witness of the density hypothesis -/

section ScN

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (J' : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (k : Fin (Module.finrank ℝ E))

/-- **The statement for `secScN`** (`x` half; the `y` half and `L_a`, `P_a` are
`saQJVC_prop412_two_joint_sec`, `saQJVC_prop412_LP_joint_sec` with the same density proof). -/
theorem saQJVC_prop412_two_joint_secScN :
    IsScSmooth {x : ((ScBanach.const ℂ).prod ((
        (secScN J' hsm G δ h0 hmono hA hδ hδ0 hG).prod
          (secScN J' hsm G δ h0 hmono hA hδ hδ0 hG)).prod
          (saQJVB_GS δ h0 hmono E))) 0 | x.1 ≠ 0}
      ((saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
        saQJVC_parOp (saQJVC_inclDD δ h0 hmono
          (sectionsDense_twoSpheres J' hsm G δ h0 hmono hA hδ hδ0 hG)) 0) :=
  (saQJVC_prop412_two_joint_sec J q δ h0 hmono k A
    (sectionsDense_twoSpheres J' hsm G δ h0 hmono hA hδ hδ0 hG)).1.1

end ScN

/-- **The density hypothesis is satisfiable**: for the almost complex structure `ncJ_hyp.acs` on
`ℝ²` and the weights `nodeWeights` there is an atlas at the constant map `0` whose smooth
sections are dense in every level. -/
theorem saQJVC_sectionsDense_witness :
    ∃ A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)),
      SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 := by
  obtain ⟨A, hsm, G, hA, hG, -⟩ := twoSpheres_levels_nodeWeights ncJ_hyp.acs (0 : NcJR2)
  exact ⟨A, sectionsDense_twoSpheres ncJ_hyp.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG⟩

end GWMemoir
