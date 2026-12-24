import GWMemoir.G2C3

/-!
# The polyfold structure and the strong bundle of a family with bundle data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13, §3.6 (pp. 91–98,
Proposition 3.39), Theorems 1.6 and 1.10, read through the 2021 book, Properties (19.3),
Theorem 19.5.3 and Definitions 17.7.1–17.7.4.

Input: a family of uniformizers `Φ_i : G_i ⋉ O_i → C`, `i ∈ κ`, with finite groups, the conditions
`G1ycData` for an invariant `λ`, bundle data `D_i`, a cocycle `T` and the local condition
(`G2cData`).

**The choice of the transition data.**  With isotropy the Properties (19.3) do not determine
transition data for a family of uniformizers up to equivalence: at a point with a central isotropy
element `c ≠ 1` the germ through `h ∈ M(Φ_i, Φ_j)`, `i ≠ j`, may be replaced by the punctured germ
through `c h`.  The bundle is compatible only with the germs along which `λ` is continuous.  So the
transition data are taken here from the construction in the proof of Theorem 3.13 (`g2cTD`), for
which this is known (`g2cTD_germ`), and not from the existence statement (`gwTransitionData`).

* `g2cTD H`, `g2cTD_germ`: transition data whose maps are core-smooth germs.
* `g2cHm H`, `g2cGCT H`, `g2cS H`: the metrizable natural topology of `|C|`, the GCT, the polyfold
  construction; **`g2c_polyfold`**: (ZHOU) and effectiveness, as in `memoir_polyfold_structure`.
* `G2cIx`: the indices which are the chosen index of their uniformizer (all, if `Φ` is injective);
  every uniformizer of the family has such an index.  `g2cLU H i`: the local uniformizer.
* **`g2c_localData`**, **`g2c_trans`**: `G2cTrans` from the local condition.
* **`g2cBdl`**, **`g2cBdlF`**, **`g2c_339`**, **`g2cBdlC`**: the vector bundle GCT, the strong
  bundle uniformizers, Proposition 3.39 and the covering family; **`g2c_strongBundle`**: Theorem
  1.10.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BasicConstruction

open GroupoidStr (TransitionSet)

/-! ## 1. The transition data -/

section TD

variable {C : GroupoidalCategory.{1}} {κ : Type} {Φ : κ → C.Uniformizer}
  {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  {I : G1ycInv Φ Λ} (H : G1ycData Φ I)

/-- Systems of core-smooth germs for all pairs of uniformizers. -/
def g2cSys (Ψ Ψ' : (g1ycUC Φ).Unif) : ChartSystem (g1ycCS I) Ψ Ψ' :=
  (exists_chartSystem (g1yc_thm313 H.loc_all) Ψ Ψ').some

/-- **The transition data** of Theorem 3.13 made of core-smooth germs. -/
def g2cTD : (g1ycUC Φ).TransitionData :=
  transitionDataOf (g2cSys H) (g1yc_thm313 H.loc_all) g1yc_csClosed H.hPF

/-- **The maps of `g2cTD` are core-smooth germs**: `λ` is continuous along them. -/
theorem g2cTD_germ {Ψ Ψ' : (g1ycUC Φ).Unif} (h : Ψ.1.Trans Ψ'.1) :
    ∃ V, TransGerm (g1ycUC Φ) (g1ycCS I) Ψ Ψ' h V ((g2cTD H).map Ψ Ψ' h) :=
  ⟨_, mapS_germ (g2cSys H) g1yc_csClosed h⟩

variable [Countable κ]

/-- The natural topology of `|C|` is metrizable. -/
theorem g2cHm : @MetrizableSpace C.OrbitSpace ((basicOf (g1ycUC Φ) (g2cTD H)).natTop H.hB) :=
  metrizable_of_theorem_3_22 _ _ H.hB (H.h322 _) (H.h16 _)

/-- **The GCT `C`** with the natural topology of `|C|`. -/
abbrev g2cGCT : GCT.{1} := (basicOf (g1ycUC Φ) (g2cTD H)).toGCTOfMetrizable H.hB (g2cHm H)

/-- **The polyfold construction** of the family. -/
abbrev g2cS : (g2cGCT H).PolyfoldConstruction := toPolyfoldConstruction (g2cHm H)

theorem g2cS_isEffective : (g2cS H).IsEffective := isEffective_toPolyfoldConstruction _ H.hLF

theorem g2cS_isZhou : (g2cS H).IsZhou :=
  proposition_19_5_7 (g2cHm H)
    (isZhou_of_forall_isTangentFaithfulAt (basicOf (g1ycUC Φ) (g2cTD H)) H.hB H.hTF)

/-- **The polyfold structure on `|C|`** with the transition data `g2cTD`: (ZHOU), effectiveness and
the polyfold class. -/
theorem g2c_polyfold : (basicOf (g1ycUC Φ) (g2cTD H)).IsZhou ∧ (g2cS H).IsZhou ∧
    (g2cS H).IsEffective ∧ Nonempty (PolyfoldClass (g2cGCT H).toGroupoidStr.OrbitSpace) :=
  polyfold_isZhou_isEffective _ H.hB (g2cHm H) H.hTF H.hLF

end TD

/-! ## 2. The uniformizers and the local data on the transition sets -/

section Loc

variable {C : GroupoidalCategory.{1}} {κ : Type} {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O]

variable (Φ) in
theorem g2c_mem_F (i : κ) (q : (Φ i).O) : Φ i ∈ (g1ycUC Φ).F ((Φ i).obj q) := ⟨i, rfl, q, rfl⟩

variable (Φ) in
/-- `Φ_i` as a member of the construction. -/
def g2cUi (i : κ) : (g1ycUC Φ).Unif := ⟨Φ i, _, g2c_mem_F Φ i (Classical.arbitrary _)⟩

variable (Φ) in
/-- **The indices which are the chosen index of their uniformizer.** -/
def G2cIx : Type := {i : κ // g1ycIdx (g2cUi Φ i) = i}

/-- Every uniformizer of the family is `Φ_{i'}` for some `i'` in `G2cIx`. -/
theorem g2cIx_exists (i : κ) : ∃ i' : G2cIx Φ, Φ i'.1 = Φ i := by
  have h : Φ i = Φ (g1ycIdx (g2cUi Φ i)) := g1ycIdx_spec (g2cUi Φ i)
  refine ⟨⟨g1ycIdx (g2cUi Φ i), ?_⟩, h.symm⟩
  exact congrArg g1ycIdx (Subtype.ext h.symm :
    g2cUi Φ (g1ycIdx (g2cUi Φ i)) = g2cUi Φ i)

/-- For an injective family every index is in `G2cIx`. -/
theorem g2cIx_of_injective (h : Injective Φ) (i : κ) :
    g1ycIdx (g2cUi Φ i) = i :=
  h (g1ycIdx_spec (g2cUi Φ i)).symm

theorem g2cIx_cov (h : G1ycCov Φ) : G1ycCov fun i : G2cIx Φ => Φ i.1 := fun α => by
  obtain ⟨i, q, hq⟩ := h α
  obtain ⟨i', e⟩ := g2cIx_exists (Φ := Φ) i
  have key : ∀ A : C.Uniformizer, A = Φ i → ∃ q, C.toGroupoidStr.Isomorphic α (A.obj q) := by
    rintro _ rfl; exact ⟨q, hq⟩
  exact ⟨i', key _ e⟩

instance [Countable κ] : Countable (G2cIx Φ) := inferInstanceAs (Countable {_i : κ // _})

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ]

theorem g1ycLamOf_self (I : G1ycInv Φ Λ) {i j i' j' : κ} (hi : i' = i) (hj : j' = j)
    (hA : Φ i = Φ i') (hB : Φ j = Φ j') (a : (Φ i).Trans (Φ j)) :
    g1ycLamOf I hA hB a = I.lam i j a := by
  subst hi hj
  rfl

theorem g2c_lam_eq (I : G1ycInv Φ Λ) (i j : G2cIx Φ) (a : (Φ i.1).Trans (Φ j.1)) :
    g1ycLam I (g2cUi Φ i.1) (g2cUi Φ j.1) a = I.lam i.1 j.1 a :=
  g1ycLamOf_self I i.2 j.2 _ _ a

variable [IsTopologicalGroup Λ] [T2Space Λ] [Countable κ] {I : G1ycInv Φ Λ} (H : G1ycData Φ I)

/-- **The local uniformizer `Φ_i`** of the GCT. -/
abbrev g2cLU (i : G2cIx Φ) : (g2cGCT H).LocalUniformizer :=
  toLocalUniformizer (g2cHm H) (g2c_mem_F Φ i.1 (Classical.arbitrary _))

theorem g2cLU_mem (i : G2cIx Φ) (q : (Φ i.1).O) :
    g2cLU H i ∈ (g2cS H).F ((Φ i.1).obj q) := g2c_mem_F Φ i.1 q

theorem g2cLU_mem' (i : G2cIx Φ) : ∃ α, g2cLU H i ∈ (g2cS H).F α :=
  ⟨_, g2cLU_mem H i (Classical.arbitrary _)⟩

theorem g2cLU_cov : G1ycCov fun i => (g2cLU H i).toUniformizer := g2cIx_cov H.cov

variable {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}

variable (D) in
/-- The bundle data over the local uniformizers. -/
abbrev g2cD (i : G2cIx Φ) : GwIsoBunData (g2cLU H i).toUniformizer (F i.1) := D i.1

variable (T) in
/-- The cocycle over the local uniformizers. -/
abbrev g2cT : G2cCocycle (Φ := fun i => (g2cLU H i).toUniformizer) (g2cD H D) :=
  T.comap Subtype.val

/-- **The local data on the transition sets from the local condition**: near `a ∈ M(Φ_i, Φ_j)` the
transitions are the germ through `a` along which `λ` is continuous, so the bundle map of the
local condition is `T_b` for all `b` near `a`. -/
theorem g2c_localData (i j : G2cIx Φ) (hL : G2cLoc I T i.1 j.1)
    (a : (g2cS H).Tr (mbU (g2cS H) (g2cLU_mem' H) i) (mbU (g2cS H) (g2cLU_mem' H) j)) :
    G2cLocalData (g2cT H T) (g2cS H) (g2cLU_mem' H) i j a := by
  let a' : (Φ i.1).Trans (Φ j.1) := a
  obtain ⟨V, G, Θ, hV, haV, hGa, hsrc, hl, hc, hΘ⟩ := hL.exists_germ a'
  obtain ⟨V₂, hV₂, haV₂, hm, hs₂, -, -, ht₂, hc₂⟩ :=
    g2cTD_germ H (Ψ := g2cUi Φ i.1) (Ψ' := g2cUi Φ j.1) a'
  have hc₂' : ContinuousOn (fun q => I.lam i.1 j.1
      ((g2cTD H).map (g2cUi Φ i.1) (g2cUi Φ j.1) a' q)) V₂ :=
    hc₂.congr fun q _ => (g2c_lam_eq I i j _).symm
  obtain ⟨g, hg⟩ := hl.base
  obtain ⟨W, hW, haW, hWs, hE⟩ := g1yc_germ_unique (I := I) hV hV₂ hsrc hs₂
    hg.isScSmoothOn.continuousOn ht₂ hc hc₂' haV haV₂ (hGa.trans hm.symm)
  let dom := (g2cTD H).dom (g2cUi Φ i.1) (g2cUi Φ j.1) a'
  have hdo : IsOpen dom := (g2cTD H).isOpen_dom _ _ _
  have had : a'.src ∈ dom := (g2cTD H).mem_dom _ _ _
  have hNo := (g2cTD H).isOpen_image_map (g2cUi Φ i.1) (g2cUi Φ j.1) a' (hW.inter hdo)
    inter_subset_right
  have hNo' : IsOpen (X := (g2cS H).Tr (mbU (g2cS H) (g2cLU_mem' H) i)
        (mbU (g2cS H) (g2cLU_mem' H) j))
      ((g2cTD H).map (g2cUi Φ i.1) (g2cUi Φ j.1) a' '' (W ∩ dom)) :=
    ((basicOf (g1ycUC Φ) (g2cTD H)).isOpen_M_iff (F := g2cTD H) rfl).2 hNo
  refine ⟨_, V, _, fun q => (G q).tgt, Θ, hNo', ⟨a'.src, ⟨haW, had⟩, hm⟩, hl, ?_⟩
  rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
  have hqV := (hWs hq).1
  have e : (g2cTD H).map (g2cUi Φ i.1) (g2cUi Φ j.1) a' q = G q := (hE hq).symm
  have key : ∀ b : (Φ i.1).Trans (Φ j.1), b = G q → b.src ∈ V ∧ b.tgt = (G b.src).tgt ∧
      ∀ (k : (D i.1).K) (hk : (D i.1).p k = b.src),
        Θ k = (D j.1).lift b.tgt (T.T i.1 j.1 b ((D i.1).fiber _ ⟨k, hk⟩)) := by
    rintro _ rfl
    have hs := hsrc q hqV
    refine ⟨by rw [hs]; exact hqV, by rw [hs], fun k hk => ?_⟩
    refine g2c_eq_lift hk ?_ (hΘ q hqV k hk)
    rw [hl.covers k (by rw [hk, hs]; exact hqV), hk, hs]
  exact key _ e

/-- **`G2cTrans` for the family.** -/
theorem g2c_trans (hH : G2cData I T) :
    G2cTrans (g2cT hH.base T) (g2cS hH.base) (g2cLU_mem' hH.base) :=
  g2c_trans_of_local fun i j a => g2c_localData hH.base i j (hH.loc_all i.1 j.1) a

/-! ## 3. The bundle -/

variable (hH : G2cData I T)

/-- **The vector bundle GCT `E → C`** of the family. -/
abbrev g2cBdl : (g2cGCT hH.base).VectorBundle :=
  g2cV (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base) (g2cLU_mem' hH.base) (g2c_trans hH)

/-- **The strong bundle uniformizers** `F̄` of the family. -/
abbrev g2cBdlF : (g2cBdl hH).StrongBundleUniformizerConstruction (g2cS hH.base) :=
  g2cFb (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base) (g2cLU_mem' hH.base) (g2c_trans hH)

/-- **Memoir Proposition 3.39 (1)** for the family. -/
theorem g2c_339 : Proposition_3_39 (g2cBdlF hH) :=
  g2c_proposition_3_39 _ _ _ _ (g2c_trans hH)

/-- **The covering family** of the strong bundle uniformizers. -/
abbrev g2cBdlC : (ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)).BundleCoveringFamily :=
  g2cCover (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base) (g2cLU_mem' hH.base) (g2c_trans hH)

/-- **Memoir Theorem 1.10 for the family**: `|E| → |C|` carries a strong polyfold bundle structure
over the polyfold structure of `|C|`, independent of the covering family. -/
theorem g2c_strongBundle :
    ∃ W : StrongPolyfoldBundle (g2cBdl hH).proj.orbitMap,
      W.polyfold = (g2cS hH.base).polyfoldClass (g2cS_isZhou hH.base) ∧
      ∀ c : (ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)).BundleCoveringFamily,
        W = bundleOf (g2cS_isZhou hH.base) (g2cS_isEffective hH.base)
          (ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)) c :=
  g2c_theorem_1_10 _ _ _ _ (g2c_trans hH) (g2cS_isZhou hH.base) (g2cS_isEffective hH.base)
    fun i q => g2cLU_mem hH.base i q

end Loc

end GWMemoir
