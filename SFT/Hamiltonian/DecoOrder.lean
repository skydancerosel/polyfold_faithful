import SFT.Invariance.DecoWeights

/-!
# Decorations along isomorphisms, and with a given order of the orbits

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8: a decoration of a building is an order of the ends with a marker at each end.

* `exists_perm_map_eq`, `koszul_map`: a list with a given image; the Koszul sign of the images under an injective map.
* `Building.Deco.Along f d d'`: the isomorphism `f` carries the decoration `d` to `d'`, up to positive factors at the markers. `Building.Deco.Along.map`, `symm`, `trans`.
* **`Building.Deco.exists_order`**: a decoration for which the orbits at the ends stand in a given order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Lists -/

/-- A list whose image is a permutation of `m` has a permutation whose image is `m`. -/
theorem exists_perm_map_eq {S L : Type*} (f : S → L) : ∀ (m : List L) (l : List S), (l.map f).Perm m → ∃ l' : List S, l'.Perm l ∧ l'.map f = m
  | [], l, h => ⟨[], by rw [List.map_eq_nil_iff.1 h.eq_nil], rfl⟩
  | a :: m, l, h => by
    classical
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.symm.subset List.mem_cons_self)
    have h1 := List.perm_cons_erase hx
    obtain ⟨l', h2, h3⟩ := exists_perm_map_eq f m (l.erase x) ((List.perm_cons (f x)).1 ((h1.map f).symm.trans h))
    exact ⟨x :: l', (h2.cons x).trans h1.symm, by rw [List.map_cons, h3]⟩

/-- The Koszul sign of the images under an injective map. -/
theorem koszul_map {S L : Type*} {f : S → L} (hf : Injective f) (odd : L → Prop) (s t : List S) : Weyl.koszul odd (s.map f) (t.map f) = Weyl.koszul (fun x => odd (f x)) s t := by
  classical
  have hi : ∀ x, (t.map f).idxOf (f x) = t.idxOf x := fun x => by
    induction t with
    | nil => rfl
    | cons a t ih => rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]; simp only [beq_iff_eq, hf.eq_iff, Bool.cond_eq_ite]
  rw [Weyl.koszul_eq, Weyl.koszul_eq, Weyl.koszulExp, Weyl.koszulExp, Weyl.invs_eq_sum, Weyl.invs_eq_sum]
  congr 1
  refine Fintype.sum_equiv (finCongr (List.length_map f)) _ _ fun i => Fintype.sum_equiv (finCongr (List.length_map f)) _ _ fun j => ?_
  simp only [List.get_eq_getElem, List.getElem_map, hi, finCongr_apply, Fin.val_cast, Fin.lt_def]

namespace Building

/-! ## 2. Decorations -/

section Order

variable {bp : orbits H → Q}

/-- **A decoration for which the orbits at the ends stand in a given order.** -/
theorem Deco.exists_order {k : ℕ} {o : OrbitsStar H → ℝ} {u : Building H k o} (d : Deco bp u) {LN LP : List (OrbitsStar H)} (hN : u.inv.2.1 = LN) (hP : u.inv.2.2 = LP) : ∃ d' : Deco bp u, d'.ray = d.ray ∧ d'.N.map u.data.orbit = LN ∧ d'.P.map u.data.orbit = LP := by
  have h1 : ((d.N.map u.data.orbit : List _) : Multiset (OrbitsStar H)) = LN := (labels_eq_coe d.nodupN d.memN _).symm.trans hN
  have h2 : ((d.P.map u.data.orbit : List _) : Multiset (OrbitsStar H)) = LP := (labels_eq_coe d.nodupP d.memP _).symm.trans hP
  obtain ⟨N', pN, eN⟩ := exists_perm_map_eq u.data.orbit LN d.N (Multiset.coe_eq_coe.1 h1)
  obtain ⟨P', pP, eP⟩ := exists_perm_map_eq u.data.orbit LP d.P (Multiset.coe_eq_coe.1 h2)
  exact ⟨{ d with N := N', P := P', nodupN := pN.nodup_iff.2 d.nodupN, nodupP := pP.nodup_iff.2 d.nodupP, memN := fun x => pN.mem_iff.trans (d.memN x), memP := fun x => pP.mem_iff.trans (d.memP x) }, rfl, eN, eP⟩

end Order

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} {α β γ : Building H 3 (δ.δ 0).δ}

/-- **The isomorphism `f` carries the decoration `d` to `d'`**: the lists of the ends are mapped to each other, and the markers up to positive factors. -/
structure Deco.Along (f : Iso α β) (d : Deco bp α) (d' : Deco bp β) : Prop where
  N : d'.N = d.N.map f.φ.φ
  P : d'.P = d.P.map f.φ.φ
  ray : ∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray (f.φ.φ x) = r • f.φ.D x (d.ray x)

theorem Deco.map_ray (f : Iso α β) (d : Deco bp α) (x : α.dom.S) : (d.map f).ray (f.φ.φ x) = f.φ.D x (d.ray x) := by
  change f.φ.D (f.φ.φ.symm (f.φ.φ x)) (d.ray (f.φ.φ.symm (f.φ.φ x))) = _
  rw [f.φ.φ.symm_apply_apply]

theorem Deco.Along.map (f : Iso α β) (d : Deco bp α) : Deco.Along f d (d.map f) := ⟨rfl, rfl, fun x _ => ⟨1, one_pos, by rw [Deco.map_ray, one_smul]⟩⟩

theorem Deco.Along.trans {f : Iso α β} {g : Iso β γ} {d : Deco bp α} {d' : Deco bp β} {d'' : Deco bp γ} (h : Deco.Along f d d') (h' : Deco.Along g d' d'') : Deco.Along (f.trans g) d d'' where
  N := by rw [h'.N, h.N, List.map_map]; rfl
  P := by rw [h'.P, h.P, List.map_map]; rfl
  ray x hx := by
    obtain ⟨r, hr, h1⟩ := h.ray x hx
    obtain ⟨r', hr', h2⟩ := h'.ray (f.φ.φ x) (by rwa [f.mem_pos, f.mem_neg])
    refine ⟨r' * r, mul_pos hr' hr, h2.trans ?_⟩
    rw [h1, map_smul, smul_smul]
    exact congrArg _ (DFunLike.congr_fun (NodedSurface.Iso.D_trans f.φ g.φ x) (d.ray x)).symm

theorem Deco.Along.symm {f : Iso α β} {d : Deco bp α} {d' : Deco bp β} (h : Deco.Along f d d') : Deco.Along f.symm d' d where
  N := by rw [h.N, List.map_map]; exact (List.map_id'' (fun x => f.φ.φ.symm_apply_apply x) _).symm
  P := by rw [h.P, List.map_map]; exact (List.map_id'' (fun x => f.φ.φ.symm_apply_apply x) _).symm
  ray y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, f.φ.φ x = y := ⟨_, f.φ.φ.apply_symm_apply y⟩
    obtain ⟨r, hr, h1⟩ := h.ray x (by rwa [f.mem_pos, f.mem_neg] at hy)
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    change d.ray (f.φ.φ.symm (f.φ.φ x)) = r⁻¹ • f.φ.symm.D (f.φ.φ x) (d'.ray (f.φ.φ x))
    rw [h1, map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, f.φ.φ.symm_apply_apply, f.φ.D_symm_apply]

theorem Deco.Along.refl_iff {d d' : Deco bp α} : Deco.Along (Iso.refl α) d d' ↔ d'.N = d.N ∧ d'.P = d.P ∧ ∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • d.ray x := by
  have h1 : ∀ x v, (Iso.refl α).φ.D x v = v := fun x v => DFunLike.congr_fun (NodedSurface.Iso.D_refl x) v
  have h2 : ∀ L : List α.dom.S, L.map (Iso.refl α).φ.φ = L := fun L => List.map_id'' (fun _ => rfl) L
  refine ⟨fun h => ⟨h.N.trans (h2 _), h.P.trans (h2 _), fun x hx => ?_⟩, fun ⟨h3, h4, h5⟩ => ⟨h3.trans (h2 _).symm, h4.trans (h2 _).symm, fun x hx => ?_⟩⟩
  · obtain ⟨r, hr, h6⟩ := h.ray x hx
    exact ⟨r, hr, h6.trans (congrArg _ (h1 x _))⟩
  · obtain ⟨r, hr, h6⟩ := h5 x hx
    exact ⟨r, hr, h6.trans (congrArg _ (h1 x _)).symm⟩

/-- The orbits at the ends in the order of the decoration are the same. -/
theorem Deco.Along.orbits {f : Iso α β} {d : Deco bp α} {d' : Deco bp β} (h : Deco.Along f d d') : d'.N.map β.data.orbit = d.N.map α.data.orbit ∧ d'.P.map β.data.orbit = d.P.map α.data.orbit := by
  have ho := f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt
  rw [h.N, h.P, List.map_map, List.map_map]
  exact ⟨List.map_congr_left fun x _ => ho x, List.map_congr_left fun x _ => ho x⟩

/-- The word of a list of ends depends only on the orbits. -/
theorem goodWord_congr {k : ℕ} {o : OrbitsStar H → ℝ} {v u : Building H k o} {L : List v.dom.S} {L' : List u.dom.S} (h : L.map v.data.orbit = L'.map u.data.orbit) : goodWord v L = goodWord u L' := by
  have h1 : ∀ {w : Building H k o} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
  rw [h1, h1, h]

end Building

end SFT
