import SFT.Building.InterleaveInsert

/-!
# Insertion of trivial cylinders, 2: the building

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

Let `T` be a distribution of the floors of buildings `y_c` to the floors `0, …, M`, and let matching angles at the new interface pairs be given.

* `Pattern.GoodAngles A`: the angles match.
* `Pattern.partBld`, `Pattern.agree_part`: the floor `j` of `y_c`, together with all inserted cylinders on the floor `f_c(j)`, is a part of the new building.
* **`Pattern.isBuilding`**: the new data are a stable building of height `M + 1`. Stability is used in this form: every floor contains a component of some `y_c` which is not a trivial cylinder.
* `Pattern.isTrivialCyl_pt`: a component of `y_c` is a trivial cylinder of the new building exactly if it is one of `y_c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface CylEnd BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ} {K S : Type} [Finite K] [Finite S]

namespace Pattern

variable {y : K → Building H k δ} (T : Pattern y S) (A : T.Str → ℕ → T.Pt → T.Pt → Set (E2 × E2))

/-- **The angles match** at the new interface pairs. -/
def GoodAngles : Prop := ∀ s i x x', T.Low s i x → T.Upp s (i + 1) x' → T.dom.IsAngle x x' (A s i x x') ∧
  ∀ v ∈ A s i x x', ∃ q, T.dom.IsDirLimit (T.data A).u x v.1 q ∧ T.dom.IsDirLimit (T.data A).u x' v.2 q

/-! ## 1. The floors -/

/-- The floor `j` of `y_c`. -/
theorem isPart_floor (c : K) (j : Fin ((y c).data.top + 1)) : (y c).data.IsPart {x | x ∈ univ ∧ (y c).data.floor x = j} j j :=
  (y c).isBuilding.isRange_univ.isPart_floor (y c).isBuilding (by
    obtain ⟨x, h1, h2⟩ := (y c).isBuilding.nontrivial j (Nat.le_of_lt_succ j.2)
    exact ⟨x, trivial, h1, h2⟩)

variable (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- The floor `j` of `y_c` as a building of height one. -/
def flr (c : K) (j : Fin ((y c).data.top + 1)) : Building H k δ := (y c).restrict hk hδ (isPart_floor c j)

theorem top_flr (c : K) (j : Fin ((y c).data.top + 1)) : (flr (y := y) hk hδ c j).data.top = 0 := Nat.sub_self _

/-- The inclusion. -/
def flrIncl (c : K) (j : Fin ((y c).data.top + 1)) : (flr (y := y) hk hδ c j).dom.S → (y c).dom.S := (y c).dom.incl (isPart_floor c j).clopen

theorem agree_flr (c : K) (j : Fin ((y c).data.top + 1)) : Agree (flrIncl hk hδ c j) (flr (y := y) hk hδ c j).data (y c).data j := (isPart_floor c j).agree

theorem floor_flrIncl (c : K) (j : Fin ((y c).data.top + 1)) (w) : (y c).data.floor (flrIncl hk hδ c j w) = j := ((y c).dom.incl_mem (isPart_floor c j).clopen w).2

theorem exists_flrIncl {c : K} {j : Fin ((y c).data.top + 1)} {x : (y c).dom.S} (h : (y c).data.floor x = j) : ∃ w, flrIncl hk hδ c j w = x := ((y c).dom.range_incl (isPart_floor c j).clopen).superset ⟨trivial, h⟩

/-- The inserted cylinders on the floor `f_c(j)`. -/
abbrev CylAt (c : K) (j : ℕ) : Type := {p : T.Cyl // p.1.2 = T.f c j}

/-- The surface of the part. -/
abbrev partDom (c : K) (j : Fin ((y c).data.top + 1)) : NodedSurface := NodedSurface.dUnion (Building.famS (flr (y := y) hk hδ c j).dom CylEnd.Sp (T.CylAt c j))

/-- **The floor `j` of `y_c` with the inserted cylinders on `f_c(j)`.** -/
def partBld (c : K) (j : Fin ((y c).data.top + 1)) : BuildingData H (T.partDom hk hδ c j) := Building.plusData (flr (y := y) hk hδ c j) fun p : T.CylAt c j => T.orb p.1.1.1

theorem isBuilding_part (c : K) (j : Fin ((y c).data.top + 1)) : (T.partBld hk hδ c j).IsBuilding k δ := Building.isBuilding_plusData _ hk hδ (top_flr hk hδ c j)

theorem isFlat_part (c : K) (j : Fin ((y c).data.top + 1)) : (T.partBld hk hδ c j).IsFlat := isFlat_dUnion

/-- The inclusions of the summands. -/
def partMap (c : K) (j : Fin ((y c).data.top + 1)) : ∀ i, (Building.famS (flr (y := y) hk hδ c j).dom CylEnd.Sp (T.CylAt c j) i).S → T.dom.S
  | none => fun w => T.pt c (flrIncl hk hδ c j w)
  | some p => fun w => T.cp p.1 w

/-- The inclusion of the part. -/
def partIncl (c : K) (j : Fin ((y c).data.top + 1)) (x : (T.partDom hk hδ c j).S) : T.dom.S := T.partMap hk hδ c j x.1 x.2

theorem isEmb_partIncl (c : K) (j : Fin ((y c).data.top + 1)) : NodedSurface.IsEmb (X := T.dom) (Y := T.partDom hk hδ c j) (T.partIncl hk hδ c j) := by
  refine NodedSurface.isEmb_dDesc (κ := T.partMap hk hδ c j) (fun i => ?_) fun i i' w w' h => ?_
  · match i with
    | none => exact (T.isEmb_pt c).comp (agree_flr hk hδ c j).emb
    | some p => exact T.isEmb_cp p.1
  · match i, i', w, w', h with
    | none, none, _, _, _ => rfl
    | none, some p, w, w', h => exact (T.pt_ne_cp h).elim
    | some p, none, w, w', h => exact (T.pt_ne_cp h.symm).elim
    | some p, some p', w, w', h => rw [Subtype.ext (T.cp_fst h)]

variable {T A}

theorem angle_eq_empty {x x' : T.dom.S} (h : ¬ T.Link x x') : (T.data A).angle x x' = ∅ := eq_empty_of_forall_notMem fun _ ⟨s, i, h1, h2, _⟩ => h ⟨s, i, h1, h2⟩

theorem fl_partIncl (c : K) (j : Fin ((y c).data.top + 1)) (x) : T.fl (T.partIncl hk hδ c j x) = T.f c j := by
  obtain ⟨(_ | p), w⟩ := x
  · exact congrArg (T.f c) (floor_flrIncl hk hδ c j w)
  · exact p.2

theorem link_floor {x x' : T.Pt} (h : T.fl x = T.fl x') : ¬ T.Link x x' := fun h1 => by
  have := h1.fl_eq; omega

/-- **The floor with the inserted cylinders is a part of the new data.** -/
theorem agree_part (c : K) (j : Fin ((y c).data.top + 1)) : Agree (T.partIncl hk hδ c j) (T.partBld hk hδ c j) (T.data A) (T.f c j) := by
  have hv := agree_flr (y := y) hk hδ c j
  have hvf := (flr (y := y) hk hδ c j).isBuilding.isFlat (top_flr hk hδ c j)
  have hC := T.isFlat_part hk hδ c j
  have hsp : ∀ p : T.CylAt c j, (Building.famS (flr (y := y) hk hδ c j).dom CylEnd.Sp (T.CylAt c j) (some p)).nodes = ∅ := fun p => nodes_spheres
  exact {
    emb := T.isEmb_partIncl hk hδ c j
    floor := fun x => (fl_partIncl hk hδ c j x).trans (Nat.zero_add _).symm
    nodes := fun x x' => by
      have hf : T.fl (T.partIncl hk hδ c j x) = T.fl (T.partIncl hk hδ c j x') := (fl_partIncl hk hδ c j x).trans (fl_partIncl hk hδ c j x').symm
      refine T.mem_nodes.trans (Iff.trans ?_ NodedSurface.mem_nodes_dUnion.symm)
      constructor
      · rintro (⟨c', w, w', h, e, e'⟩ | h | h)
        · obtain ⟨(_ | p), a⟩ := x
          · obtain ⟨(_ | p'), a'⟩ := x'
            · obtain rfl := T.pt_fst e
              have e1 := T.pt_inj e
              have e2 := T.pt_inj e'
              subst e1 e2
              exact ⟨none, a, a', ((hv.isNode_iff _ _).1 h).1, rfl, rfl⟩
            · exact (T.pt_ne_cp e'.symm).elim
          · exact (T.pt_ne_cp e.symm).elim
        · exact (link_floor hf h).elim
        · exact (link_floor hf.symm h).elim
      · rintro ⟨(_ | p), a, a', h, rfl, rfl⟩
        · refine Or.inl ⟨c, _, _, (hv.isNode_iff a a').2 ⟨h, (hvf.floor a).trans (hvf.floor a').symm⟩, rfl, rfl⟩
        · rw [hsp] at h; exact h.elim
    node_mem := fun x x' h => by
      obtain ⟨c', w, w', h1, e, rfl⟩ := isNode_iff.1 h
      obtain ⟨(_ | p), a⟩ := x
      · obtain rfl := T.pt_fst e
        have e1 := T.pt_inj e
        subst e1
        obtain ⟨b, rfl⟩ := exists_flrIncl hk hδ (h1.2.symm.trans (floor_flrIncl hk hδ c j a))
        exact ⟨NodedSurface.dInj none b, rfl⟩
      · exact (T.pt_ne_cp e.symm).elim
    mark := fun x => by
      obtain ⟨(_ | p), a⟩ := x
      · exact hv.mark a
      · exact iff_of_false (fun h => h) fun h => h
    pos := fun x => by
      rw [mem_posAll, hC.posAll]
      obtain ⟨(_ | p), a⟩ := x
      · refine T.low_pt.trans ((hv.pos a).trans ?_)
        rw [hvf.posAll]; rfl
      · exact T.low_cp
    neg := fun x => by
      rw [mem_negAll, hC.negAll]
      obtain ⟨(_ | p), a⟩ := x
      · refine T.upp_pt.trans ((hv.neg a).trans ?_)
        rw [hvf.negAll]; rfl
      · exact T.upp_cp
    orbit := fun x => by
      obtain ⟨(_ | p), a⟩ := x <;> rfl
    a := fun x => by
      obtain ⟨(_ | p), a⟩ := x <;> rfl
    u := fun x => by
      obtain ⟨(_ | p), a⟩ := x <;> rfl
    angle := fun x x' => by
      rw [hC.angle, angle_eq_empty (link_floor ((fl_partIncl hk hδ c j x).trans (fl_partIncl hk hδ c j x').symm)), preimage_empty] }

/-! ## 2. The building -/

theorem floor_node (x x' : T.dom.S) (h : s(x, x') ∈ T.dom.nodes) : (T.data A).floor x = (T.data A).floor x' ∨ (T.data A).IsIface x x' ∨ (T.data A).IsIface x' x := by
  rcases T.mem_nodes.1 h with ⟨c, w, w', h1, rfl, rfl⟩ | h1 | h1
  · exact Or.inl (congrArg (T.f c) h1.2)
  · exact Or.inr (Or.inl (isIface_iff.2 h1))
  · exact Or.inr (Or.inr (isIface_iff.2 h1))

theorem Low.orbit_eq {s : T.Str} {i : ℕ} {x : T.Pt} (h : T.Low s i x) : (T.data A).orbit x = some (T.orb s) := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, rfl, rfl, rfl⟩
  · exact if_pos (Or.inl rfl)
  · exact T.orb_pos c z

theorem Upp.orbit_eq {s : T.Str} {i : ℕ} {x : T.Pt} (h : T.Upp s i x) : (T.data A).orbit x = some (T.orb s) := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, q, h1, rfl, rfl, rfl⟩ | ⟨c, q, rfl, rfl, rfl⟩
  · exact if_pos (Or.inr rfl)
  · exact ((y c).isBuilding.orbit_iface _ _ h1).symm.trans (T.orb_pos c z)
  · exact T.orb_neg c q

/-- Every point lies in one of the parts. -/
theorem exists_partIncl (x : T.dom.S) : ∃ c, ∃ j, ∃ w, T.partIncl hk hδ c j w = x := by
  rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
  · obtain ⟨a, ha⟩ := exists_flrIncl (y := y) hk hδ (c := c) (j := ⟨(y c).data.floor w, Nat.lt_succ_of_le ((y c).isBuilding.floor_le w)⟩) (x := w) rfl
    exact ⟨c, _, NodedSurface.dInj none a, congrArg (T.pt c) ha⟩
  · obtain ⟨c, j, hj, h⟩ := T.surj p.1.2 (T.fl_le (T.cp p w))
    exact ⟨c, ⟨j, Nat.lt_succ_of_le hj⟩, NodedSurface.dInj (𝒴 := Building.famS (flr (y := y) hk hδ c ⟨j, Nat.lt_succ_of_le hj⟩).dom CylEnd.Sp (T.CylAt c j)) (some ⟨p, h.symm⟩) w, rfl⟩

include hk hδ in
/-- The trivial cylinders among the components of the `y_c`. -/
theorem isTrivialCyl_pt {c : K} {x : (y c).dom.S} : (T.data A).IsTrivialCyl (T.pt c x) ↔ (y c).data.IsTrivialCyl x := by
  obtain ⟨w, hw⟩ := exists_flrIncl (y := y) hk hδ (c := c) (j := ⟨(y c).data.floor x, Nat.lt_succ_of_le ((y c).isBuilding.floor_le x)⟩) (x := x) rfl
  have h1 := (agree_part (A := A) (T := T) hk hδ c ⟨_, Nat.lt_succ_of_le ((y c).isBuilding.floor_le x)⟩).isTrivialCyl_iff floor_node (NodedSurface.dInj none w)
  have h2 := (agree_flr (y := y) hk hδ c ⟨_, Nat.lt_succ_of_le ((y c).isBuilding.floor_le x)⟩).isTrivialCyl_iff (y c).isBuilding.floor_node w
  have h3 := (agree_dUnion (Building.isFlat_famD (S := T.CylAt c ((y c).data.floor x)) ((flr (y := y) hk hδ c ⟨_, Nat.lt_succ_of_le ((y c).isBuilding.floor_le x)⟩).isBuilding.isFlat (top_flr hk hδ c _))
    fun p => isFlat_cylD (T.orb p.1.1.1)) none).isTrivialCyl_iff (fun _ _ _ => Or.inl rfl) w
  exact (iff_of_eq (congrArg (fun z => (T.data A).IsTrivialCyl (T.pt c z)) hw)).symm.trans (h1.symm.trans (h3.symm.trans (h2.trans (iff_of_eq (congrArg (fun z => (y c).data.IsTrivialCyl z) hw)))))

include hk hδ in
/-- **The new data are a stable building.** -/
theorem isBuilding (hA : T.GoodAngles A) : (T.data A).IsBuilding k δ := by
  refine IsBuilding.of_cover (I := Σ c, Fin ((y c).data.top + 1)) (fun a => agree_part hk hδ a.1 a.2) (fun a => T.isBuilding_part hk hδ a.1 a.2) (fun x => ?_) hk hδ ?_ T.fl_le (fun x hx => hx.1) (fun x hx => hx.1) floor_node
    (fun x x' h => angle_eq_empty fun h1 => h (isIface_iff.2 h1)) (fun x x' h _ => ?_) fun m hm => ?_
  · obtain ⟨c, j, w, h⟩ := exists_partIncl (T := T) hk hδ x
    exact ⟨⟨c, j⟩, w, h⟩
  · refine disjoint_left.2 fun x hx ⟨p, hp, hxp⟩ => ?_
    obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.1 hxp
    rcases T.mem_nodes.1 hp with ⟨c, w, w', h1, rfl, rfl⟩ | h1 | h1
    · have h0 := (y c).isBuilding.node_not_punct h1
      rcases hx with (hx | hx) | hx
      · exact h0 (Or.inr (T.upp_pt.1 hx.2))
      · exact disjoint_left.1 (y c).isBuilding.free_nodal (Or.inl (Or.inr hx)) ⟨_, h1.1, Sym2.mem_mk_left _ _⟩
      · exact h0 (Or.inl (T.low_pt.1 hx.2))
    · obtain ⟨s, i, h2, h3⟩ := h1
      rcases hx with (hx | hx) | hx
      · obtain ⟨-, s', i', h4⟩ := hx; exact h2.ne_upp h4
      · rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
        · exact disjoint_left.1 (y c).isBuilding.disjoint_mark_punct hx (Or.inl (T.low_pt.1 ⟨_, _, h2⟩))
        · exact hx
      · have h4 := Link.fl_eq ⟨s, i, h2, h3⟩
        have h5 : T.fl x = T.M := hx.1
        have := T.fl_le x'; omega
    · obtain ⟨s, i, h3, h2⟩ := h1
      rcases hx with (hx | hx) | hx
      · have h5 : T.fl x = 0 := hx.1
        have := h2.fl_eq; omega
      · rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
        · exact disjoint_left.1 (y c).isBuilding.disjoint_mark_punct hx (Or.inr (T.upp_pt.1 ⟨_, _, h2⟩))
        · exact hx
      · obtain ⟨-, s', i', h4⟩ := hx; exact h4.ne_upp h2
  · obtain ⟨s, i, h1, h2⟩ := isIface_iff.1 h
    obtain ⟨h3, h4⟩ := hA s i x x' h1 h2
    have h5 : (T.data A).angle x x' = A s i x x' := by
      ext v
      refine ⟨fun ⟨s', i', h1', _, h6⟩ => ?_, fun h6 => ⟨s, i, h1, h2, h6⟩⟩
      obtain rfl := h1.strand h1'
      obtain rfl : i = i' := h1.fl_eq.symm.trans h1'.fl_eq
      exact h6
    exact ⟨h1.orbit_eq.trans h2.orbit_eq.symm, h5 ▸ h3, fun v hv => h4 v (h5 ▸ hv)⟩
  · obtain ⟨c, j, hj, rfl⟩ := T.surj m hm
    obtain ⟨x, rfl, hx⟩ := (y c).isBuilding.nontrivial j hj
    exact ⟨T.pt c x, rfl, fun h => hx ((isTrivialCyl_pt hk hδ).1 h)⟩

end Pattern

end SFT
