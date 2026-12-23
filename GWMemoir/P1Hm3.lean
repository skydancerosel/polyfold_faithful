import GWMemoir.P1Hm2
import Polyfold.Chapter8.TangentLocal

/-!
# Restriction of uniformizers and a locally finite shrinking of a family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, §3.5 and Theorem 1.6: a
covering family of charts of `Z` with any index type is replaced by a countable, locally finite
one, which gives the same topology and the same polyfold structure.

* `P1hmLocAt`, `P1hmLocT`: the local comparison of two charts, also of two categories;
  `p1hm_localTrans_iff`: in one category it is `T4gLocalTrans`; `p1hm_localTrans_symm`,
  **`p1hm_localTrans_trans`**: for the inverse, and through a third chart;
* **`p1hmRestr`**: the restriction of a uniformizer with trivial group to a nonempty open set;
  `p1hmRestr_incl`: the inclusion is a local transition;
* `P1hmShr Φ`: a locally finite shrinking: open sets `V_i ⊆ O_i` which still cover `Z`, with locally
  finite images; **`p1hm_exists_shr`**;
* `P1hmShr.fam`: the shrunk family, indexed by the `i` with `V_i ≠ ∅`; **`P1hmShr.countable`**: the
  index type is countable; `P1hmShr.hG'`, `.hL`, `.hSC`, `.count`, `.closed`, `.pf`: it has all the
  properties of `Φ` and is point-finite; **`P1hmShr.top_eq`**: the topology of `Z` is unchanged;
* **`P1hmShr.theorem_3_22`**, **`P1hmShr.polyfold`**: Theorem 3.22 and the polyfold structure for
  the shrunk family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 1. Local transitions -/

section LocAt

variable {ι₁ ι₂ ι₃ : Type} {Ob₁ : ι₁ → Set (StableMap om m k d)}
  {Ob₂ : ι₂ → Set (StableMap om m k d)} {Ob₃ : ι₃ → Set (StableMap om m k d)}
  {h₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {h₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {h₃ : ∀ α ∈ ⋃ i, Ob₃ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The local comparison of two charts at a pair of points**, for charts of two categories of
stable maps: an sc-diffeomorphism `τ` of an open neighbourhood of `q` onto an open set, with
`τ(q) = q'` and `A(x) ≅ B(τ x)`. -/
def P1hmLocAt (A : (t4gCat Ob₁ h₁).Uniformizer) (B : (t4gCat Ob₂ h₂).Uniformizer) (q : A.O)
    (q' : B.O) : Prop :=
  ∃ (V : Set A.O) (τ : A.O → B.O) (g : B.O → A.O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
    (∀ x ∈ V, Nonempty (StableMap.Iso (A.obj x).1 (B.obj (τ x)).1)) ∧
    A.P.IsScDiffeoOn B.P τ g V (τ '' V)

/-- **The local comparison of two charts** at every pair of points with isomorphic objects. -/
def P1hmLocT (A : (t4gCat Ob₁ h₁).Uniformizer) (B : (t4gCat Ob₂ h₂).Uniformizer) : Prop :=
  ∀ q q', Nonempty (StableMap.Iso (A.obj q).1 (B.obj q').1) → P1hmLocAt A B q q'

variable {A : (t4gCat Ob₁ h₁).Uniformizer} {B : (t4gCat Ob₂ h₂).Uniformizer}
  {C : (t4gCat Ob₃ h₃).Uniformizer}

theorem P1hmLocAt.symm {q : A.O} {q' : B.O} (h : P1hmLocAt A B q q') : P1hmLocAt B A q' q := by
  obtain ⟨V, τ, g, hV, hq, rfl, hi, hd⟩ := h
  have e : g '' (τ '' V) = V := hd.symm.image_eq
  refine ⟨τ '' V, g, τ, hd.isOpen_target, mem_image_of_mem τ hq, hd.left_inv q hq, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hd.left_inv x hx]
    obtain ⟨f⟩ := hi x hx
    exact ⟨f.symm⟩
  · rw [e]; exact hd.symm

theorem P1hmLocAt.trans {q : A.O} {q' : B.O} {q'' : C.O} (h : P1hmLocAt A B q q')
    (h' : P1hmLocAt B C q' q'') : P1hmLocAt A C q q'' := by
  obtain ⟨V, τ, g, hV, hq, rfl, hi, hd⟩ := h
  obtain ⟨V', τ', g', hV', hq', rfl, hi', hd'⟩ := h'
  have ho : IsOpen (V ∩ τ ⁻¹' V') := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hV hV'
  have h1 := hd.restrict ho inter_subset_left
  have hsub : τ '' (V ∩ τ ⁻¹' V') ⊆ V' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  rw [← h1.image_eq] at h1
  have h2 := hd'.restrict h1.isOpen_target hsub
  have h3 := h2.comp h1
  refine ⟨V ∩ τ ⁻¹' V', τ' ∘ τ, g ∘ g', ho, ⟨hq, hq'⟩, rfl, fun x hx => ?_, ?_⟩
  · obtain ⟨f⟩ := hi x hx.1
    obtain ⟨f'⟩ := hi' _ hx.2
    exact ⟨f.trans f'⟩
  · rw [h3.image_eq]
    exact h3

/-- **The local comparison is symmetric.** -/
theorem P1hmLocT.symm (h : P1hmLocT A B) : P1hmLocT B A := fun q q' ⟨f⟩ =>
  (h q' q ⟨f.symm⟩).symm

/-- **The local comparison through a third chart** which meets all common objects. -/
theorem P1hmLocT.trans (h : P1hmLocT A B) (h' : P1hmLocT B C)
    (hB : ∀ q q', Nonempty (StableMap.Iso (A.obj q).1 (C.obj q').1) →
      ∃ p, Nonempty (StableMap.Iso (A.obj q).1 (B.obj p).1)) : P1hmLocT A C := fun q q' ⟨f⟩ => by
  obtain ⟨p, ⟨e⟩⟩ := hB q q' ⟨f⟩
  exact (h q p ⟨e⟩).trans (h' p q' ⟨e.symm.trans f⟩)

end LocAt

section Trans

variable {A B C : (t4gCat Ob haut).Uniformizer}

/-- **The local transition property through isomorphic objects.** -/
theorem p1hm_localTrans_iff : T4gLocalTrans Ob haut A B ↔ P1hmLocT A B :=
  ⟨fun h q q' ⟨f⟩ => h (t4gTr q q' f), fun h e => h e.src e.tgt (t4g_iso_of_trans e)⟩

/-- **The local transition property is symmetric.** -/
theorem p1hm_localTrans_symm (h : T4gLocalTrans Ob haut A B) : T4gLocalTrans Ob haut B A :=
  p1hm_localTrans_iff.2 (p1hm_localTrans_iff.1 h).symm

/-- **The local transition property through a third chart** which meets all common objects. -/
theorem p1hm_localTrans_trans (h : T4gLocalTrans Ob haut A B) (h' : T4gLocalTrans Ob haut B C)
    (hB : ∀ q q', Nonempty (StableMap.Iso (A.obj q).1 (C.obj q').1) →
      ∃ p, Nonempty (StableMap.Iso (A.obj q).1 (B.obj p).1)) : T4gLocalTrans Ob haut A C :=
  p1hm_localTrans_iff.2 ((p1hm_localTrans_iff.1 h).trans (p1hm_localTrans_iff.1 h') hB)

end Trans

/-! ## 2. The restriction of a uniformizer -/

section Restr

universe u

variable {C : GroupoidalCategory.{u}}

/-- **The restriction of a uniformizer with trivial group** to a nonempty open set `V ⊆ O`. -/
def p1hmRestr (Φ : C.Uniformizer) (V : Set Φ.O) [Nonempty V] (hV : IsOpen V)
    (hs : Subsingleton Φ.G) : C.Uniformizer :=
  have hp : ParacompactSpace V := Φ.P.paracompactSpace_subtype V
  have h1 : ∀ (g : Φ.G) (x : Φ.O), g • x = x := fun g x => by
    rw [Subsingleton.elim g 1, one_smul]
  let act : MulAction Φ.G V :=
    { smul := fun g v => ⟨g • v.1, (h1 g v.1).symm ▸ v.2⟩
      one_smul := fun v => Subtype.ext (one_smul _ v.1)
      mul_smul := fun g h v => Subtype.ext (mul_smul g h v.1) }
  { O := V
    paraO := hp
    P := Φ.P.restrictOpen hV
    G := Φ.G
    act := act
    smooth_smul := fun g => by
      have e : (fun v : V => g • v) = id := funext fun v => Subtype.ext (h1 g v.1)
      rw [e]
      exact MPolyfold.isScSmoothMap_id
    functor :=
      { obj := fun v => Φ.obj v.1
        mor := fun p => Φ.mor (p.1, p.2.1)
        src_mor := fun p => Φ.src_mor (p.1, p.2.1)
        tgt_mor := fun p => Φ.tgt_mor (p.1, p.2.1)
        mor_comp := fun p p' h => Φ.functor.mor_comp (p.1, p.2.1) (p'.1, p'.2.1)
          (congrArg Subtype.val h)
        mor_unit := fun v => Φ.functor.mor_unit v.1 }
    injective_obj := fun v v' h => Subtype.ext (Φ.injective_obj h)
    full := by
      refine (GroupoidFunctor.full_iff _).2 fun v v' ψ hs ht => ?_
      obtain ⟨g, hg, hm⟩ := Φ.exists_smul_eq_mor hs ht
      exact ⟨(g, v), rfl, Subtype.ext hg, hm⟩
    faithful := by
      refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs ht he => ?_
      have h2 := congrArg Prod.fst (Φ.mor_injective he)
      exact Prod.ext h2 hs }

variable (Φ : C.Uniformizer) (V : Set Φ.O) [Nonempty V] (hV : IsOpen V) (hs : Subsingleton Φ.G)

theorem p1hmRestr_obj (v : V) : (p1hmRestr Φ V hV hs).obj v = Φ.obj v.1 := rfl

theorem p1hmRestr_G : Subsingleton (p1hmRestr Φ V hV hs).G := hs

theorem p1hmRestr_sc (h : SecondCountableTopology Φ.O) :
    SecondCountableTopology (p1hmRestr Φ V hV hs).O :=
  inferInstanceAs (SecondCountableTopology V)

end Restr

/-- **The inclusion of the restriction** is a local transition at every point. -/
theorem p1hmRestr_locAt (Φ : (t4gCat Ob haut).Uniformizer) (V : Set Φ.O) [Nonempty V]
    (hV : IsOpen V) (hs : Subsingleton Φ.G) (v : V) :
    P1hmLocAt (p1hmRestr Φ V hV hs) Φ v v.1 := by
  have := Φ.P.paracompactSpace_subtype V
  have hd := MPolyfold.isScDiffeoOn_subtypeVal (P := Φ.P) hV
  have hd' : (Φ.P.restrictOpen hV).IsScDiffeoOn Φ.P Subtype.val (MPolyfold.openRetraction V) univ
      (Subtype.val '' (univ : Set V)) := by
    rw [hd.image_eq]
    exact hd
  exact ⟨univ, Subtype.val, MPolyfold.openRetraction V, isOpen_univ, mem_univ _, rfl,
    fun x _ => ⟨StableMap.Iso.refl _⟩, hd'⟩

/-- **The local transition property for the restriction and the chart.** -/
theorem p1hmRestr_incl (Φ : (t4gCat Ob haut).Uniformizer) (V : Set Φ.O) [Nonempty V]
    (hV : IsOpen V) (hs : Subsingleton Φ.G) :
    T4gLocalTrans Ob haut (p1hmRestr Φ V hV hs) Φ :=
  p1hm_localTrans_iff.2 fun v q ⟨f⟩ => by
    have e : v.1 = q := t4g_eq_of_iso (Φ := Φ) f
    subst e
    exact p1hmRestr_locAt Φ V hV hs v

/-! ## 3. A locally finite shrinking -/

section Shr

variable {κ : Type*} (Φ : κ → (t4gCat Ob haut).Uniformizer)

/-- **A locally finite shrinking of the family `Φ`**: open sets `V_i ⊆ O_i` whose images cover `Z`
and are locally finite. -/
structure P1hmShr where
  V : ∀ i, Set (Φ i).O
  isOpen : ∀ i, IsOpen (V i)
  cover : ∀ z, ∃ i, ∃ x ∈ V i, p1hmπ Φ i x = z
  locFin : @LocallyFinite _ _ (p1hmTop Φ) fun i => p1hmπ Φ i '' V i

variable {Φ}

/-- **There is a locally finite shrinking** if `Z` is metrizable. -/
theorem p1hm_exists_shr (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ) (hcov : P1hmCov Φ)
    (hm : @MetrizableSpace _ (p1hmTop Φ)) : Nonempty (P1hmShr Φ) :=
  let ⟨V, h1, h2, h3⟩ := p1hm_shrink hG hL hcov hm
  ⟨⟨V, h1, h2, h3⟩⟩

namespace P1hmShr

variable (S : P1hmShr Φ) (hG : ∀ i, Subsingleton (Φ i).G)

/-- The indices of the nonempty sets of the shrinking. -/
def Idx : Type _ := {i : κ // (S.V i).Nonempty}

instance (i : S.Idx) : Nonempty (S.V i.1) := i.2.to_subtype

/-- **The shrunk family**: the restrictions of the charts to the nonempty sets `V_i`. -/
def fam (i : S.Idx) : (t4gCat Ob haut).Uniformizer :=
  p1hmRestr (Φ i.1) (S.V i.1) (S.isOpen i.1) (hG i.1)

lemma π_eq (i : S.Idx) (v : S.V i.1) : p1hmπ (S.fam hG) i v = p1hmπ Φ i.1 v.1 := rfl

theorem range_π (i : S.Idx) : range (p1hmπ (S.fam hG) i) = p1hmπ Φ i.1 '' S.V i.1 := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem hG' (i : S.Idx) : Subsingleton (S.fam hG i).G := hG i.1

/-- Every chart of `Φ` is compatible with every chart of the shrunk family. -/
theorem loc_left (hL : P1hmLoc Φ) (i : S.Idx) (j : κ) :
    T4gLocalTrans Ob haut (S.fam hG i) (Φ j) :=
  p1hm_localTrans_trans (p1hmRestr_incl _ _ _ _) (hL i.1 j) fun v _ _ =>
    ⟨v.1, ⟨StableMap.Iso.refl _⟩⟩

theorem loc_right (hL : P1hmLoc Φ) (i : κ) (j : S.Idx) :
    T4gLocalTrans Ob haut (Φ i) (S.fam hG j) :=
  p1hm_localTrans_symm (S.loc_left hG hL j i)

/-- **The local transition property of the shrunk family.** -/
theorem hL (hL : P1hmLoc Φ) : P1hmLoc (S.fam hG) := fun i j =>
  p1hm_localTrans_trans (p1hmRestr_incl _ _ _ _) (S.loc_right hG hL i.1 j) fun v _ _ =>
    ⟨v.1, ⟨StableMap.Iso.refl _⟩⟩

/-- **The shrunk family covers `Z`.** -/
theorem cov : P1hmCov (S.fam hG) := fun α => by
  obtain ⟨i, x, hx, h⟩ := S.cover ((t4gCat Ob haut).π α)
  obtain ⟨f⟩ := p1hm_π_iff.1 h
  exact ⟨⟨i, x, hx⟩, ⟨x, hx⟩, ⟨f.symm⟩⟩

/-- **The shrinking does not change the topology of `Z`.** -/
theorem top_eq (hL : P1hmLoc Φ) (hcov : P1hmCov Φ) : p1hmTop (S.fam hG) = p1hmTop Φ :=
  p1hmTop_eq (S.cov hG) hcov (S.loc_left hG hL) (S.loc_right hG hL)

theorem hSC (h : ∀ i, SecondCountableTopology (Φ i).O) (i : S.Idx) :
    SecondCountableTopology (S.fam hG i).O := p1hmRestr_sc _ _ _ _ (h i.1)

/-- **The images of the shrunk charts are locally finite.** -/
theorem locFin' : @LocallyFinite _ _ (p1hmTop Φ) fun i => range (p1hmπ (S.fam hG) i) := by
  let _ := p1hmTop Φ
  have h := S.locFin.comp_injective (g := (Subtype.val : S.Idx → κ)) Subtype.val_injective
  refine h.subset fun i => ?_
  rw [S.range_π hG i]
  exact subset_rfl

/-- **Every point of `Z` lies in finitely many of the shrunk charts.** -/
theorem pf : P1hmPF (S.fam hG) := fun z => by
  let _ := p1hmTop Φ
  exact (S.locFin' hG).point_finite z

include hG in
/-- **The index type of the shrunk family is countable**, if `Z` is second countable. -/
theorem countable (hsc : @SecondCountableTopology _ (p1hmTop Φ)) : Countable S.Idx := by
  let _ := p1hmTop Φ
  choose t ht hf using S.locFin' hG
  obtain ⟨s, hs, hst⟩ := TopologicalSpace.countable_cover_nhds ht
  refine countable_univ_iff.1 ((hs.biUnion fun z _ => (hf z).countable).mono fun i _ => ?_)
  obtain ⟨v⟩ : Nonempty (S.V i.1) := inferInstance
  obtain ⟨z, hz, hv⟩ := mem_iUnion₂.1 (hst.symm ▸ mem_univ (p1hmπ (S.fam hG) i v))
  exact mem_iUnion₂.2 ⟨z, hz, _, ⟨v, rfl⟩, hv⟩

section Main

variable (hL : P1hmLoc Φ) (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ)
  (hcl : P1hmClosed Φ)

include hL hSC hct in
/-- Countably many of the shrunk charts suffice. -/
theorem count : P1hmCount (S.fam hG) := by
  have := S.countable hG (p1hm_secondCountable hG hL hSC hct)
  exact (S.cov hG).count

include hL hct hcl in
/-- **The closure condition of the shrunk family.** -/
theorem closed : P1hmClosed (S.fam hG) := by
  refine (p1hm_closed_iff_regular (S.hG' hG) (S.hL hG hL) (S.cov hG)).2 ?_
  rw [S.top_eq hG hL hct.cov]
  exact p1hm_regular hG hL hct.cov hcl

include hL hSC hct hcl in
/-- **Memoir Theorem 3.22 for the shrunk family**, for every transition data. -/
theorem theorem_3_22 (T : (p1hmUC (S.fam hG)).TransitionData) :
    Theorem_3_22 (p1hmUC (S.fam hG)) T :=
  p1hm_theorem_3_22 (S.hG' hG) (S.hL hG hL) (S.hSC hG hSC) (S.count hG hL hSC hct)
    (S.closed hG hL hct hcl) T

/-- The transition data of the shrunk family from Theorem 3.13. -/
def TD : (p1hmUC (S.fam hG)).TransitionData :=
  gwTransitionData (p1hm_theorem_3_13 (S.hG' hG) (S.hL hG hL)) p1hm_csClosed
    (p1hm_pointFinite (S.pf hG))

include hSC hct hcl in
/-- **The polyfold structure on `Z` for the shrunk family**, whose natural topology is the topology
`p1hmTop Φ` of the original family. -/
theorem polyfold :
    (basicOf _ (S.TD hG hL)).natTop (p1hmHB (S.cov hG)) = p1hmTop Φ ∧
    ∃ hm : @MetrizableSpace (t4gCat Ob haut).OrbitSpace
        ((basicOf _ (S.TD hG hL)).natTop (p1hmHB (S.cov hG))),
      (basicOf _ (S.TD hG hL)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (S.TD hG hL)).toGCTOfMetrizable (p1hmHB (S.cov hG))
        hm).toGroupoidStr.OrbitSpace) :=
  ⟨(p1hm_natTop (S.cov hG) (S.hL hG hL) _ _).trans (S.top_eq hG hL hct.cov),
    p1hm_polyfold (S.hG' hG) (S.hL hG hL) (S.hSC hG hSC) (S.count hG hL hSC hct)
      (S.closed hG hL hct hcl) _⟩

end Main

end P1hmShr

end Shr

end GWMemoir
