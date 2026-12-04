/-
Copyright (c) 2026 Keito Takeyama
Released under the MIT license.

Sharp Bounds, Structural Hierarchy, and Exact Nordhaus-Gaddum Inequalities for
Section-4 P-Matchings (Unsolved Science FORM-21120 / arXiv:1805.03334).

Resolves Open Questions OP-1 and OP-4 of Fenstermacher, Ganguly, Hedetniemi,
and Laskar for all four remaining Section-4 matching classes:
  1. Closed-neighborhood independent matchings (`betaCn`, Defs. 4.5, 4.8),
  2. Open-neighborhood independent matchings (`betaOn`, Defs. 4.6, 4.7),
  3. Edge-irredundant matchings (`betaEIR`, Def. 4.2),
  4. Vertex-irredundant matchings (`betaVIR`, Def. 4.1).

Pure Lean 4.36.0 core (zero external imports, standard axioms only).
-/

namespace Section4PMatchings

/-! ## 0. Self-Contained Pure-Core List and Cardinality Lemmas -/

private theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfab
    exact hnd.1 (heq ▸ hb)

private theorem nodup_append_helper {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a as ih =>
    rw [List.nodup_cons] at h₁
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with ha | ha
    · exact h₁.1 ha
    · exact hdisj a (List.mem_cons_self ..) ha

private theorem nodup_flatMap_helper {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    apply nodup_append_helper
    · exact hf a (List.mem_cons_self ..)
    · exact ih hnd.2
        (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    · intro x hxa hxas
      rcases List.mem_flatMap.mp hxas with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hxa hxb

private theorem erase_length_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {l : List α} (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head]
    · have hxs : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm hax)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hxs
      omega

private theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α]
    {a b : α} {l : List α} (hne : a ≠ b) (ha : a ∈ l) :
    a ∈ l.erase b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hbx : b = x
    · subst hbx
      simp only [List.erase_cons_head]
      cases ha with
      | head => exact absurd rfl hne
      | tail _ h => exact h
    · have hbeq : (x == b) = false := beq_false_of_ne (Ne.symm hbx)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      cases ha with
      | head => exact List.mem_cons_self ..
      | tail _ h => exact List.mem_cons_of_mem x (ih h)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_erase_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have hle := nodup_length_le_of_subset hnd.2 hsub'
    have her := erase_length_of_mem ha
    simp only [List.length_cons]
    omega

private theorem nodup_length_le_fin {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) :
    l.length ≤ n := by
  have hle : l.length ≤ (List.finRange n).length :=
    nodup_length_le_of_subset hnd (fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at hle
  exact hle

private theorem nodup_get_inj {α : Type} :
    ∀ {l : List α} (_ : l.Nodup) (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: as, hnd, i, j, hij => by
    rw [List.nodup_cons] at hnd
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨j' + 1, hj⟩ =>
      exfalso
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnd.1 (hij ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | ⟨i' + 1, hi⟩, ⟨0, _⟩ =>
      exfalso
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnd.1 (hij.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
    | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at hij
      have hsub := nodup_get_inj hnd.2 ⟨i', Nat.lt_of_succ_lt_succ hi⟩
        ⟨j', Nat.lt_of_succ_lt_succ hj⟩ hij
      exact Fin.ext (congrArg (fun x : Fin as.length => x.val + 1) hsub)

private theorem filter_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem filter_add_not_filter {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem filter_eq_of_subset_nodup {α : Type} [DecidableEq α]
    {p : α → Bool} {sub full : List α}
    (hndSub : sub.Nodup) (hndFull : full.Nodup)
    (hiff : ∀ x, x ∈ sub ↔ x ∈ full ∧ p x = true) :
    sub.length = (full.filter p).length := by
  apply Nat.le_antisymm
  · apply nodup_length_le_of_subset hndSub
    intro x hx
    rw [List.mem_filter]
    exact (hiff x).mp hx
  · apply nodup_length_le_of_subset (hndFull.filter p)
    intro x hx
    rw [List.mem_filter] at hx
    exact (hiff x).mpr hx

private theorem filter_disjoint_add_le {α : Type} (p q : α → Bool) (l : List α)
    (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hdisj x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

/-! ## 1. Finite Simple Graphs and Complement -/

/-- A finite simple graph on `Fin n` with decidable symmetric irreflexive adjacency. -/
structure SimpleGraph (n : Nat) : Type where
  adj : Fin n → Fin n → Prop
  loopless : ∀ u, ¬ adj u u
  symm : ∀ {u v}, adj u v → adj v u
  decAdj : DecidableRel adj

attribute [instance] SimpleGraph.decAdj

/-- Graph complement on `Fin n`. -/
def SimpleGraph.compl {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  loopless _ h := h.1 rfl
  symm := fun h => ⟨h.1.symm, fun hvu => h.2 (G.symm hvu)⟩
  decAdj := fun _ _ =>
    letI := G.decAdj
    inferInstance

theorem SimpleGraph.ne_of_adj {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v) :
    u ≠ v := fun heq => G.loopless u (heq ▸ h)

theorem SimpleGraph.compl_adj_iff {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    G.compl.adj u v ↔ u ≠ v ∧ ¬ G.adj u v := Iff.rfl

theorem SimpleGraph.compl_compl_adj {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    G.compl.compl.adj u v ↔ G.adj u v := by
  rw [SimpleGraph.compl_adj_iff, SimpleGraph.compl_adj_iff]
  constructor
  · intro ⟨hne, hnot⟩
    by_cases hadj : G.adj u v
    · exact hadj
    · exact False.elim (hnot ⟨hne, hadj⟩)
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ?_⟩
    intro ⟨_, hnot⟩
    exact hnot hadj

/-- Closed neighborhood membership: `u ∈ N_G[w]`. -/
def closedAdj {n : Nat} (G : SimpleGraph n) (w u : Fin n) : Prop :=
  w = u ∨ G.adj w u

/-! ## 2. Definitions of the Section-4 Matching Classes and Parameters -/

/-- List of endpoints covered by a matching `M`. -/
def edgeVerts {n : Nat} (M : List (Fin n × Fin n)) : List (Fin n) :=
  M.flatMap (fun e => [e.1, e.2])

theorem edgeVerts_length {n : Nat} (M : List (Fin n × Fin n)) :
    (edgeVerts M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [edgeVerts, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem mem_edgeVerts_iff {n : Nat} {M : List (Fin n × Fin n)} {x : Fin n} :
    x ∈ edgeVerts M ↔ ∃ e ∈ M, x = e.1 ∨ x = e.2 := by
  simp only [edgeVerts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- A classical matching in `G`: pairwise vertex-disjoint edges of `G`. -/
def IsMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2) ∧ (edgeVerts M).Nodup

/-- An induced (strong) matching (`beta_*`). -/
def IsInducedMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧
    ∀ i j : Fin M.length, i ≠ j →
      let e₁ := M.get i
      let e₂ := M.get j
      ¬ G.adj e₁.1 e₂.1 ∧ ¬ G.adj e₁.1 e₂.2 ∧ ¬ G.adj e₁.2 e₂.1 ∧ ¬ G.adj e₁.2 e₂.2

/-- A closed-neighborhood independent matching (`beta_cn`, Defs. 4.5 and 4.8). -/
def IsCnbrMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧
    ∀ i j : Fin M.length, i ≠ j → ∀ w : Fin n,
      let e₁ := M.get i
      let e₂ := M.get j
      ¬ (closedAdj G w e₁.1 ∧ closedAdj G w e₁.2 ∧ closedAdj G w e₂.1 ∧ closedAdj G w e₂.2)

/-- An open-neighborhood independent matching (`beta_on`, Defs. 4.6 and 4.7). -/
def IsOnbrMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧
    ∀ i j : Fin M.length, i ≠ j → ∀ w : Fin n,
      let e₁ := M.get i
      let e₂ := M.get j
      ¬ (G.adj w e₁.1 ∧ G.adj w e₁.2 ∧ G.adj w e₂.1 ∧ G.adj w e₂.2)

/-- An edge-irredundant matching (`beta^e_IR`, Def. 4.2). -/
def IsEIRMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧
    ∀ e ∈ M, ∃ w : Fin n, w ∉ edgeVerts M ∧ (G.adj w e.1 ∨ G.adj w e.2)

/-- A vertex-irredundant matching (`beta^v_IR`, Def. 4.1). -/
def IsVIRMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧
    ∀ e ∈ M, ∃ w : Fin n, w ∉ edgeVerts M ∧
      ((G.adj w e.1 ∧ ∀ u ∈ edgeVerts M, G.adj w u → u = e.1) ∨
       (G.adj w e.2 ∧ ∀ u ∈ edgeVerts M, G.adj w u → u = e.2))

theorem IsMatching.length_le_half {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsMatching G M) : 2 * M.length ≤ n := by
  have hle := nodup_length_le_fin hM.2
  rw [edgeVerts_length] at hle
  exact hle

theorem IsMatching.edge_ne {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsMatching G M) {e : Fin n × Fin n} (he : e ∈ M) : e.1 ≠ e.2 :=
  G.ne_of_adj (hM.1 e he)

/-- Helper to search the maximum `k ≤ bound` satisfying `P k`. -/
noncomputable def findMax (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => by
    letI := Classical.propDecidable (P (k + 1))
    exact if P (k + 1) then k + 1 else findMax P k

theorem findMax_le {P : Nat → Prop} : ∀ bound : Nat, findMax P bound ≤ bound
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold findMax
    split
    · exact Nat.le_refl (k + 1)
    · exact Nat.le_trans (findMax_le k) (Nat.le_succ k)

theorem le_findMax {P : Nat → Prop} {k bound : Nat} (hk : k ≤ bound) (hP : P k) :
    k ≤ findMax P bound := by
  induction bound with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    exact Nat.le_refl 0
  | succ b ih =>
    unfold findMax
    split
    · exact hk
    · next hnot =>
      cases Nat.eq_or_lt_of_le hk with
      | inl heq => exact False.elim (hnot (heq ▸ hP))
      | inr hlt => exact ih (Nat.lt_succ_iff.mp hlt)

theorem findMax_spec {P : Nat → Prop} (h0 : P 0) : ∀ bound : Nat, P (findMax P bound)
  | 0 => h0
  | k + 1 => by
    unfold findMax
    split
    · next hp => exact hp
    · exact findMax_spec h0 k

/-- Maximum matching number `beta_1(G)`. -/
noncomputable def beta1 {n : Nat} (G : SimpleGraph n) : Nat :=
  findMax (fun k => ∃ M : List (Fin n × Fin n), IsMatching G M ∧ M.length = k) n

/-- Induced matching number `beta_*(G)`. -/
noncomputable def betaStar {n : Nat} (G : SimpleGraph n) : Nat :=
  findMax (fun k => ∃ M : List (Fin n × Fin n), IsInducedMatching G M ∧ M.length = k) n

/-- Closed-neighborhood independent matching number `beta_cn(G)`. -/
noncomputable def betaCn {n : Nat} (G : SimpleGraph n) : Nat :=
  findMax (fun k => ∃ M : List (Fin n × Fin n), IsCnbrMatching G M ∧ M.length = k) n

/-- Open-neighborhood independent matching number `beta_on(G)`. -/
noncomputable def betaOn {n : Nat} (G : SimpleGraph n) : Nat :=
  findMax (fun k => ∃ M : List (Fin n × Fin n), IsOnbrMatching G M ∧ M.length = k) n

/-- Edge-irredundant matching number `beta^e_IR(G)`. -/
noncomputable def betaEIR {n : Nat} (G : SimpleGraph n) : Nat :=
  findMax (fun k => ∃ M : List (Fin n × Fin n), IsEIRMatching G M ∧ M.length = k) n

/-- Vertex-irredundant matching number `beta^v_IR(G)`. -/
noncomputable def betaVIR {n : Nat} (G : SimpleGraph n) : Nat :=
  findMax (fun k => ∃ M : List (Fin n × Fin n), IsVIRMatching G M ∧ M.length = k) n

theorem le_beta_of_exists {n : Nat} (Q : List (Fin n × Fin n) → Prop)
    (hbounded : ∀ M, Q M → M.length ≤ n)
    {M : List (Fin n × Fin n)} (hQ : Q M) :
    M.length ≤ findMax (fun k => ∃ N : List (Fin n × Fin n), Q N ∧ N.length = k) n :=
  le_findMax (hbounded M hQ) ⟨M, hQ, rfl⟩

theorem beta_le_of_forall {n : Nat} (Q : List (Fin n × Fin n) → Prop)
    (hnil : Q []) {bound : Nat} (hle : ∀ M, Q M → M.length ≤ bound) :
    findMax (fun k => ∃ M : List (Fin n × Fin n), Q M ∧ M.length = k) n ≤ bound := by
  have hspec := findMax_spec (P := fun k => ∃ M : List (Fin n × Fin n), Q M ∧ M.length = k)
    ⟨[], hnil, rfl⟩ n
  rcases hspec with ⟨M, hQ, hlen⟩
  rw [← hlen]
  exact hle M hQ

theorem exists_of_beta {n : Nat} (Q : List (Fin n × Fin n) → Prop) (hnil : Q []) :
    ∃ M : List (Fin n × Fin n),
      Q M ∧ M.length = findMax (fun k => ∃ N : List (Fin n × Fin n), Q N ∧ N.length = k) n :=
  findMax_spec (P := fun k => ∃ N : List (Fin n × Fin n), Q N ∧ N.length = k) ⟨[], hnil, rfl⟩ n

theorem IsMatching.nil {n : Nat} (G : SimpleGraph n) : IsMatching G [] :=
  ⟨(fun _ h => nomatch h), List.nodup_nil⟩

theorem IsInducedMatching.nil {n : Nat} (G : SimpleGraph n) : IsInducedMatching G [] :=
  ⟨IsMatching.nil G, fun i => Fin.elim0 i⟩

theorem IsCnbrMatching.nil {n : Nat} (G : SimpleGraph n) : IsCnbrMatching G [] :=
  ⟨IsMatching.nil G, fun i => Fin.elim0 i⟩

theorem IsOnbrMatching.nil {n : Nat} (G : SimpleGraph n) : IsOnbrMatching G [] :=
  ⟨IsMatching.nil G, fun i => Fin.elim0 i⟩

theorem IsEIRMatching.nil {n : Nat} (G : SimpleGraph n) : IsEIRMatching G [] :=
  ⟨IsMatching.nil G, fun _ h => nomatch h⟩

theorem IsVIRMatching.nil {n : Nat} (G : SimpleGraph n) : IsVIRMatching G [] :=
  ⟨IsMatching.nil G, fun _ h => nomatch h⟩

theorem le_beta1_of_exists {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsMatching G M) : M.length ≤ beta1 G :=
  le_beta_of_exists (IsMatching G) (fun _ h => by have := h.length_le_half; omega) hM

theorem beta1_le_of_forall {n : Nat} {G : SimpleGraph n} {bound : Nat}
    (hle : ∀ M, IsMatching G M → M.length ≤ bound) : beta1 G ≤ bound :=
  beta_le_of_forall (IsMatching G) (IsMatching.nil G) hle

theorem exists_of_beta1 {n : Nat} (G : SimpleGraph n) :
    ∃ M : List (Fin n × Fin n), IsMatching G M ∧ M.length = beta1 G :=
  exists_of_beta (IsMatching G) (IsMatching.nil G)

theorem le_betaStar_of_exists {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsInducedMatching G M) : M.length ≤ betaStar G :=
  le_beta_of_exists (IsInducedMatching G) (fun _ h => by have := h.1.length_le_half; omega) hM

theorem betaStar_le_of_forall {n : Nat} {G : SimpleGraph n} {bound : Nat}
    (hle : ∀ M, IsInducedMatching G M → M.length ≤ bound) : betaStar G ≤ bound :=
  beta_le_of_forall (IsInducedMatching G) (IsInducedMatching.nil G) hle

theorem exists_of_betaStar {n : Nat} (G : SimpleGraph n) :
    ∃ M : List (Fin n × Fin n), IsInducedMatching G M ∧ M.length = betaStar G :=
  exists_of_beta (IsInducedMatching G) (IsInducedMatching.nil G)

theorem le_betaCn_of_exists {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsCnbrMatching G M) : M.length ≤ betaCn G :=
  le_beta_of_exists (IsCnbrMatching G) (fun _ h => by have := h.1.length_le_half; omega) hM

theorem betaCn_le_of_forall {n : Nat} {G : SimpleGraph n} {bound : Nat}
    (hle : ∀ M, IsCnbrMatching G M → M.length ≤ bound) : betaCn G ≤ bound :=
  beta_le_of_forall (IsCnbrMatching G) (IsCnbrMatching.nil G) hle

theorem exists_of_betaCn {n : Nat} (G : SimpleGraph n) :
    ∃ M : List (Fin n × Fin n), IsCnbrMatching G M ∧ M.length = betaCn G :=
  exists_of_beta (IsCnbrMatching G) (IsCnbrMatching.nil G)

theorem le_betaOn_of_exists {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsOnbrMatching G M) : M.length ≤ betaOn G :=
  le_beta_of_exists (IsOnbrMatching G) (fun _ h => by have := h.1.length_le_half; omega) hM

theorem betaOn_le_of_forall {n : Nat} {G : SimpleGraph n} {bound : Nat}
    (hle : ∀ M, IsOnbrMatching G M → M.length ≤ bound) : betaOn G ≤ bound :=
  beta_le_of_forall (IsOnbrMatching G) (IsOnbrMatching.nil G) hle

theorem exists_of_betaOn {n : Nat} (G : SimpleGraph n) :
    ∃ M : List (Fin n × Fin n), IsOnbrMatching G M ∧ M.length = betaOn G :=
  exists_of_beta (IsOnbrMatching G) (IsOnbrMatching.nil G)

theorem le_betaEIR_of_exists {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsEIRMatching G M) : M.length ≤ betaEIR G :=
  le_beta_of_exists (IsEIRMatching G) (fun _ h => by have := h.1.length_le_half; omega) hM

theorem betaEIR_le_of_forall {n : Nat} {G : SimpleGraph n} {bound : Nat}
    (hle : ∀ M, IsEIRMatching G M → M.length ≤ bound) : betaEIR G ≤ bound :=
  beta_le_of_forall (IsEIRMatching G) (IsEIRMatching.nil G) hle

theorem exists_of_betaEIR {n : Nat} (G : SimpleGraph n) :
    ∃ M : List (Fin n × Fin n), IsEIRMatching G M ∧ M.length = betaEIR G :=
  exists_of_beta (IsEIRMatching G) (IsEIRMatching.nil G)

theorem le_betaVIR_of_exists {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsVIRMatching G M) : M.length ≤ betaVIR G :=
  le_beta_of_exists (IsVIRMatching G) (fun _ h => by have := h.1.length_le_half; omega) hM

theorem betaVIR_le_of_forall {n : Nat} {G : SimpleGraph n} {bound : Nat}
    (hle : ∀ M, IsVIRMatching G M → M.length ≤ bound) : betaVIR G ≤ bound :=
  beta_le_of_forall (IsVIRMatching G) (IsVIRMatching.nil G) hle

theorem exists_of_betaVIR {n : Nat} (G : SimpleGraph n) :
    ∃ M : List (Fin n × Fin n), IsVIRMatching G M ∧ M.length = betaVIR G :=
  exists_of_beta (IsVIRMatching G) (IsVIRMatching.nil G)

private theorem singleton_fin_eq {α : Type} {e : α} (i j : Fin [e].length) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.length_cons, List.length_nil] at hi hj
  omega

theorem IsMatching.nodup_edges {n : Nat} {G : SimpleGraph n} :
    ∀ {M : List (Fin n × Fin n)}, IsMatching G M → M.Nodup
  | [], _ => List.nodup_nil
  | e :: M, ⟨hadj, hnd⟩ => by
    simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    have hM : IsMatching G M := ⟨fun x hx => hadj x (List.mem_cons_of_mem e hx), hnd.2.2⟩
    rw [List.nodup_cons]
    refine ⟨?_, IsMatching.nodup_edges hM⟩
    intro heM
    have hmem : e.1 ∈ edgeVerts M := mem_edgeVerts_iff.mpr ⟨e, heM, Or.inl rfl⟩
    exact hnd.1 (List.mem_cons_of_mem e.2 hmem)

theorem IsMatching.disjoint_endpoints {n : Nat} {G : SimpleGraph n} :
    ∀ {M : List (Fin n × Fin n)}, IsMatching G M →
      ∀ {e₁ e₂ : Fin n × Fin n}, e₁ ∈ M → e₂ ∈ M → e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2
  | [], _, _, _, he₁, _, _ => nomatch he₁
  | e :: M, ⟨hadj, hnd⟩, e₁, e₂, he₁, he₂, hne => by
    simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    have hM : IsMatching G M := ⟨fun x hx => hadj x (List.mem_cons_of_mem e hx), hnd.2.2⟩
    rcases List.mem_cons.mp he₁ with rfl | h1M <;> rcases List.mem_cons.mp he₂ with rfl | h2M
    · exact absurd rfl hne
    · have h21 : e₂.1 ∈ edgeVerts M := mem_edgeVerts_iff.mpr ⟨e₂, h2M, Or.inl rfl⟩
      have h22 : e₂.2 ∈ edgeVerts M := mem_edgeVerts_iff.mpr ⟨e₂, h2M, Or.inr rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
      · exact hnd.1 (List.mem_cons_of_mem e₁.2 (heq ▸ h21))
      · exact hnd.1 (List.mem_cons_of_mem e₁.2 (heq ▸ h22))
      · exact hnd.2.1 (heq ▸ h21)
      · exact hnd.2.1 (heq ▸ h22)
    · have h11 : e₁.1 ∈ edgeVerts M := mem_edgeVerts_iff.mpr ⟨e₁, h1M, Or.inl rfl⟩
      have h12 : e₁.2 ∈ edgeVerts M := mem_edgeVerts_iff.mpr ⟨e₁, h1M, Or.inr rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
      · exact hnd.1 (List.mem_cons_of_mem e₂.2 (heq.symm ▸ h11))
      · exact hnd.2.1 (heq.symm ▸ h11)
      · exact hnd.1 (List.mem_cons_of_mem e₂.2 (heq.symm ▸ h12))
      · exact hnd.2.1 (heq.symm ▸ h12)
    · exact IsMatching.disjoint_endpoints hM h1M h2M hne

theorem isInducedMatching_of_mem {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsMatching G M)
    (h : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      ¬ G.adj e₁.1 e₂.1 ∧ ¬ G.adj e₁.1 e₂.2 ∧ ¬ G.adj e₁.2 e₂.1 ∧ ¬ G.adj e₁.2 e₂.2) :
    IsInducedMatching G M :=
  ⟨hM, fun i j hij => h (M.get i) (List.get_mem M i) (M.get j) (List.get_mem M j)
    (fun heq => hij (nodup_get_inj hM.nodup_edges i j heq))⟩

theorem isCnbrMatching_of_mem {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsMatching G M)
    (h : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ w : Fin n,
      ¬ (closedAdj G w e₁.1 ∧ closedAdj G w e₁.2 ∧ closedAdj G w e₂.1 ∧ closedAdj G w e₂.2)) :
    IsCnbrMatching G M :=
  ⟨hM, fun i j hij w => h (M.get i) (List.get_mem M i) (M.get j) (List.get_mem M j)
    (fun heq => hij (nodup_get_inj hM.nodup_edges i j heq)) w⟩

theorem isOnbrMatching_of_mem {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsMatching G M)
    (h : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ w : Fin n,
      ¬ (G.adj w e₁.1 ∧ G.adj w e₁.2 ∧ G.adj w e₂.1 ∧ G.adj w e₂.2)) :
    IsOnbrMatching G M :=
  ⟨hM, fun i j hij w => h (M.get i) (List.get_mem M i) (M.get j) (List.get_mem M j)
    (fun heq => hij (nodup_get_inj hM.nodup_edges i j heq)) w⟩

theorem IsMatching_congr {n : Nat} {G₁ G₂ : SimpleGraph n}
    (hadj : ∀ u v, G₁.adj u v ↔ G₂.adj u v) {M : List (Fin n × Fin n)} :
    IsMatching G₁ M ↔ IsMatching G₂ M :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun e he => (hadj _ _).mp (h1 e he), h2⟩,
   fun ⟨h1, h2⟩ => ⟨fun e he => (hadj _ _).mpr (h1 e he), h2⟩⟩

theorem IsCnbrMatching_congr {n : Nat} {G₁ G₂ : SimpleGraph n}
    (hadj : ∀ u v, G₁.adj u v ↔ G₂.adj u v) {M : List (Fin n × Fin n)} :
    IsCnbrMatching G₁ M ↔ IsCnbrMatching G₂ M := by
  have hcl : ∀ w u, closedAdj G₁ w u ↔ closedAdj G₂ w u := fun w u => by
    simp only [closedAdj, hadj]
  constructor
  · intro ⟨hM, hC⟩
    refine ⟨(IsMatching_congr hadj).mp hM, fun i j hij w hc => hC i j hij w ?_⟩
    exact ⟨(hcl _ _).mpr hc.1, (hcl _ _).mpr hc.2.1, (hcl _ _).mpr hc.2.2.1, (hcl _ _).mpr hc.2.2.2⟩
  · intro ⟨hM, hC⟩
    refine ⟨(IsMatching_congr hadj).mpr hM, fun i j hij w hc => hC i j hij w ?_⟩
    exact ⟨(hcl _ _).mp hc.1, (hcl _ _).mp hc.2.1, (hcl _ _).mp hc.2.2.1, (hcl _ _).mp hc.2.2.2⟩

theorem IsOnbrMatching_congr {n : Nat} {G₁ G₂ : SimpleGraph n}
    (hadj : ∀ u v, G₁.adj u v ↔ G₂.adj u v) {M : List (Fin n × Fin n)} :
    IsOnbrMatching G₁ M ↔ IsOnbrMatching G₂ M := by
  constructor
  · intro ⟨hM, hO⟩
    refine ⟨(IsMatching_congr hadj).mp hM, fun i j hij w hc => hO i j hij w ?_⟩
    exact ⟨(hadj _ _).mpr hc.1, (hadj _ _).mpr hc.2.1, (hadj _ _).mpr hc.2.2.1, (hadj _ _).mpr hc.2.2.2⟩
  · intro ⟨hM, hO⟩
    refine ⟨(IsMatching_congr hadj).mpr hM, fun i j hij w hc => hO i j hij w ?_⟩
    exact ⟨(hadj _ _).mp hc.1, (hadj _ _).mp hc.2.1, (hadj _ _).mp hc.2.2.1, (hadj _ _).mp hc.2.2.2⟩

theorem IsEIRMatching_congr {n : Nat} {G₁ G₂ : SimpleGraph n}
    (hadj : ∀ u v, G₁.adj u v ↔ G₂.adj u v) {M : List (Fin n × Fin n)} :
    IsEIRMatching G₁ M ↔ IsEIRMatching G₂ M := by
  constructor
  · intro ⟨hM, hE⟩
    refine ⟨(IsMatching_congr hadj).mp hM, fun e he => ?_⟩
    rcases hE e he with ⟨w, hw, h1 | h2⟩
    · exact ⟨w, hw, Or.inl ((hadj _ _).mp h1)⟩
    · exact ⟨w, hw, Or.inr ((hadj _ _).mp h2)⟩
  · intro ⟨hM, hE⟩
    refine ⟨(IsMatching_congr hadj).mpr hM, fun e he => ?_⟩
    rcases hE e he with ⟨w, hw, h1 | h2⟩
    · exact ⟨w, hw, Or.inl ((hadj _ _).mpr h1)⟩
    · exact ⟨w, hw, Or.inr ((hadj _ _).mpr h2)⟩

theorem IsVIRMatching_congr {n : Nat} {G₁ G₂ : SimpleGraph n}
    (hadj : ∀ u v, G₁.adj u v ↔ G₂.adj u v) {M : List (Fin n × Fin n)} :
    IsVIRMatching G₁ M ↔ IsVIRMatching G₂ M := by
  constructor
  · intro ⟨hM, hV⟩
    refine ⟨(IsMatching_congr hadj).mp hM, fun e he => ?_⟩
    rcases hV e he with ⟨w, hw, ⟨ha, hpriv⟩ | ⟨ha, hpriv⟩⟩
    · exact ⟨w, hw, Or.inl ⟨(hadj _ _).mp ha, fun u hu h => hpriv u hu ((hadj _ _).mpr h)⟩⟩
    · exact ⟨w, hw, Or.inr ⟨(hadj _ _).mp ha, fun u hu h => hpriv u hu ((hadj _ _).mpr h)⟩⟩
  · intro ⟨hM, hV⟩
    refine ⟨(IsMatching_congr hadj).mpr hM, fun e he => ?_⟩
    rcases hV e he with ⟨w, hw, ⟨ha, hpriv⟩ | ⟨ha, hpriv⟩⟩
    · exact ⟨w, hw, Or.inl ⟨(hadj _ _).mpr ha, fun u hu h => hpriv u hu ((hadj _ _).mp h)⟩⟩
    · exact ⟨w, hw, Or.inr ⟨(hadj _ _).mpr ha, fun u hu h => hpriv u hu ((hadj _ _).mp h)⟩⟩

theorem betaCn_compl_compl {n : Nat} (G : SimpleGraph n) : betaCn G.compl.compl = betaCn G := by
  unfold betaCn
  congr 1
  funext k
  apply propext
  constructor <;> rintro ⟨M, hM, hlen⟩
  · exact ⟨M, (IsCnbrMatching_congr G.compl_compl_adj).mp hM, hlen⟩
  · exact ⟨M, (IsCnbrMatching_congr G.compl_compl_adj).mpr hM, hlen⟩

theorem betaOn_compl_compl {n : Nat} (G : SimpleGraph n) : betaOn G.compl.compl = betaOn G := by
  unfold betaOn
  congr 1
  funext k
  apply propext
  constructor <;> rintro ⟨M, hM, hlen⟩
  · exact ⟨M, (IsOnbrMatching_congr G.compl_compl_adj).mp hM, hlen⟩
  · exact ⟨M, (IsOnbrMatching_congr G.compl_compl_adj).mpr hM, hlen⟩

theorem betaEIR_compl_compl {n : Nat} (G : SimpleGraph n) : betaEIR G.compl.compl = betaEIR G := by
  unfold betaEIR
  congr 1
  funext k
  apply propext
  constructor <;> rintro ⟨M, hM, hlen⟩
  · exact ⟨M, (IsEIRMatching_congr G.compl_compl_adj).mp hM, hlen⟩
  · exact ⟨M, (IsEIRMatching_congr G.compl_compl_adj).mpr hM, hlen⟩

theorem betaVIR_compl_compl {n : Nat} (G : SimpleGraph n) : betaVIR G.compl.compl = betaVIR G := by
  unfold betaVIR
  congr 1
  funext k
  apply propext
  constructor <;> rintro ⟨M, hM, hlen⟩
  · exact ⟨M, (IsVIRMatching_congr G.compl_compl_adj).mp hM, hlen⟩
  · exact ⟨M, (IsVIRMatching_congr G.compl_compl_adj).mpr hM, hlen⟩

/-! ## 3. OP-1: Sharp Upper Bounds, Structural Hierarchy, and Separations -/

/-- Every `cnbr` matching is an `onbr` matching. -/
theorem IsCnbrMatching.toOnbr {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsCnbrMatching G M) : IsOnbrMatching G M :=
  ⟨hM.1, fun i j hij w ⟨h1, h2, h3, h4⟩ =>
    hM.2 i j hij w ⟨Or.inr h1, Or.inr h2, Or.inr h3, Or.inr h4⟩⟩

/-- Every `vIR` matching is an `eIR` matching. -/
theorem IsVIRMatching.toEIR {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsVIRMatching G M) : IsEIRMatching G M := by
  refine ⟨hM.1, fun e he => ?_⟩
  rcases hM.2 e he with ⟨w, hw, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · exact ⟨w, hw, Or.inl h1⟩
  · exact ⟨w, hw, Or.inr h2⟩

theorem betaCn_le_betaOn {n : Nat} (G : SimpleGraph n) : betaCn G ≤ betaOn G := by
  rcases exists_of_betaCn G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact le_betaOn_of_exists hM.toOnbr

theorem betaOn_le_beta1 {n : Nat} (G : SimpleGraph n) : betaOn G ≤ beta1 G := by
  rcases exists_of_betaOn G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact le_beta1_of_exists hM.1

theorem beta1_le_half {n : Nat} (G : SimpleGraph n) : 2 * beta1 G ≤ n := by
  rcases exists_of_beta1 G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact hM.length_le_half

theorem betaStar_le_beta1 {n : Nat} (G : SimpleGraph n) : betaStar G ≤ beta1 G := by
  rcases exists_of_betaStar G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact le_beta1_of_exists hM.1

theorem betaVIR_le_betaEIR {n : Nat} (G : SimpleGraph n) : betaVIR G ≤ betaEIR G := by
  rcases exists_of_betaVIR G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact le_betaEIR_of_exists hM.toEIR

theorem betaEIR_le_beta1 {n : Nat} (G : SimpleGraph n) : betaEIR G ≤ beta1 G := by
  rcases exists_of_betaEIR G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact le_beta1_of_exists hM.1

theorem betaEIR_le_half_pred {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) :
    2 * betaEIR G + 1 ≤ n := by
  rcases exists_of_betaEIR G with ⟨M, hM, hlen⟩
  rw [← hlen]
  cases M with
  | nil => simp; exact hn
  | cons e rest =>
    rcases hM.2 e (List.mem_cons_self ..) with ⟨w, hw, _⟩
    have hnd : (w :: edgeVerts (e :: rest)).Nodup := (List.nodup_cons).mpr ⟨hw, hM.1.2⟩
    have hle := nodup_length_le_fin hnd
    rw [List.length_cons, edgeVerts_length] at hle
    omega

theorem betaEIR_zero_of_zero (G : SimpleGraph 0) : betaEIR G = 0 := by
  have := betaEIR_le_beta1 G
  have := beta1_le_half G
  omega

/-- Every `vIR` matching satisfies `3 * M.length ≤ n`. -/
theorem IsVIRMatching.three_mul_length_le {n : Nat} {G : SimpleGraph n}
    {M : List (Fin n × Fin n)} (hM : IsVIRMatching G M) : 3 * M.length ≤ n := by
  classical
  cases M with
  | nil => simp
  | cons e0 rest =>
    let M' := e0 :: rest
    have hM' : IsVIRMatching G M' := hM
    let w0 : Fin n := e0.1
    let priv (e : Fin n × Fin n) : Fin n :=
      if h : e ∈ M' then Classical.choose (hM'.2 e h) else w0
    have hpriv_eq : ∀ (e : Fin n × Fin n) (he : e ∈ M'),
        priv e = Classical.choose (hM'.2 e he) := by
      intro e he
      dsimp only [priv]
      split
      · rfl
      · contradiction
    have hpriv_out : ∀ e ∈ M', priv e ∉ edgeVerts M' := by
      intro e he
      rw [hpriv_eq e he]
      exact (Classical.choose_spec (hM'.2 e he)).1
    have hpriv_prop : ∀ e ∈ M',
        (G.adj (priv e) e.1 ∧ ∀ u ∈ edgeVerts M', G.adj (priv e) u → u = e.1) ∨
        (G.adj (priv e) e.2 ∧ ∀ u ∈ edgeVerts M', G.adj (priv e) u → u = e.2) := by
      intro e he
      rw [hpriv_eq e he]
      exact (Classical.choose_spec (hM'.2 e he)).2
    have hpriv_inj : ∀ e₁ ∈ M', ∀ e₂ ∈ M', priv e₁ = priv e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      exact Classical.byContradiction fun hne => by
        have hdisj := hM'.1.disjoint_endpoints he₁ he₂ hne
        have hp1 := hpriv_prop e₁ he₁
        have hp2 := hpriv_prop e₂ he₂
        have he₂_1 : e₂.1 ∈ edgeVerts M' := mem_edgeVerts_iff.mpr ⟨e₂, he₂, Or.inl rfl⟩
        have he₂_2 : e₂.2 ∈ edgeVerts M' := mem_edgeVerts_iff.mpr ⟨e₂, he₂, Or.inr rfl⟩
        rcases hp1 with ⟨_, huniq1⟩ | ⟨_, huniq1⟩ <;> rcases hp2 with ⟨ha2, _⟩ | ⟨ha2, _⟩
        · exact hdisj.1 (huniq1 e₂.1 he₂_1 (heq ▸ ha2)).symm
        · exact hdisj.2.1 (huniq1 e₂.2 he₂_2 (heq ▸ ha2)).symm
        · exact hdisj.2.2.1 (huniq1 e₂.1 he₂_1 (heq ▸ ha2)).symm
        · exact hdisj.2.2.2 (huniq1 e₂.2 he₂_2 (heq ▸ ha2)).symm
    have hnd_W : (M'.map priv).Nodup := nodup_map_on hpriv_inj hM'.1.nodup_edges
    have hnd_all : (M'.map priv ++ edgeVerts M').Nodup := by
      apply nodup_append_helper hnd_W hM'.1.2
      intro w hw
      rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
      exact hpriv_out e he
    have hle := nodup_length_le_fin hnd_all
    rw [List.length_append, List.length_map, edgeVerts_length] at hle
    change 3 * M'.length ≤ n
    omega

theorem betaVIR_le_third {n : Nat} (G : SimpleGraph n) : 3 * betaVIR G ≤ n := by
  rcases exists_of_betaVIR G with ⟨M, hM, hlen⟩
  rw [← hlen]
  exact hM.three_mul_length_le

/-- Triangle-free graphs automatically turn every matching into a `cnbr` matching. -/
theorem triangle_free_isCnbr {n : Nat} {G : SimpleGraph n}
    (htf : ∀ a b c : Fin n, G.adj a b → G.adj b c → ¬ G.adj a c)
    {M : List (Fin n × Fin n)} (hM : IsMatching G M) : IsCnbrMatching G M := by
  refine ⟨hM, fun i j hij w hc => ?_⟩
  have hmi := List.get_mem M i
  have hmj := List.get_mem M j
  have hne : M.get i ≠ M.get j := fun h => hij (nodup_get_inj hM.nodup_edges i j h)
  have hdisj := hM.disjoint_endpoints hmi hmj hne
  have he1 := hM.1 _ hmi
  have he2 := hM.1 _ hmj
  by_cases hw1 : w = (M.get i).1 ∨ w = (M.get i).2
  · have hwu2 : w ≠ (M.get j).1 := by
      rcases hw1 with rfl | rfl
      · exact hdisj.1
      · exact hdisj.2.2.1
    have hwv2 : w ≠ (M.get j).2 := by
      rcases hw1 with rfl | rfl
      · exact hdisj.2.1
      · exact hdisj.2.2.2
    rcases hc.2.2.1 with rfl | hwu
    · exact hwu2 rfl
    rcases hc.2.2.2 with rfl | hwv
    · exact hwv2 rfl
    exact htf w (M.get j).1 (M.get j).2 hwu he2 hwv
  · have hwu1 : w ≠ (M.get i).1 := fun h => hw1 (Or.inl h)
    have hwv1 : w ≠ (M.get i).2 := fun h => hw1 (Or.inr h)
    rcases hc.1 with rfl | hwu
    · exact hwu1 rfl
    rcases hc.2.1 with rfl | hwv
    · exact hwv1 rfl
    exact htf w (M.get i).1 (M.get i).2 hwu he1 hwv

/-- On `4` vertices, every matching is automatically `onbr` (no open neighborhood has size 4). -/
theorem isMatching_to_onbr_four {G : SimpleGraph 4} {M : List (Fin 4 × Fin 4)}
    (hM : IsMatching G M) : IsOnbrMatching G M := by
  refine ⟨hM, fun i j hij w ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hm0 := List.get_mem M i
  have hm1 := List.get_mem M j
  have hne : M.get i ≠ M.get j := fun h => hij (nodup_get_inj hM.nodup_edges _ _ h)
  have hdisj := hM.disjoint_endpoints hm0 hm1 hne
  let L4 : List (Fin 4) := [(M.get i).1, (M.get i).2, (M.get j).1, (M.get j).2]
  have hnd4 : L4.Nodup := by
    simp only [L4, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hM.edge_ne hm0, hdisj.1, hdisj.2.1⟩, ⟨hdisj.2.2.1, hdisj.2.2.2⟩, hM.edge_ne hm1⟩
  have hmem : w ∈ L4 := Classical.byContradiction fun hnotin => by
    have hnd5 : (w :: L4).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd4⟩
    have hle := nodup_length_le_fin hnd5
    simp [L4] at hle
  simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact G.loopless _ h1
  · exact G.loopless _ h2
  · exact G.loopless _ h3
  · exact G.loopless _ h4

/-- Disjointness of endpoints when mapping a `Nodup` list into edges. -/
theorem edgeVerts_map_nodup {α : Type} {n : Nat} :
    ∀ {l : List α} (_ : l.Nodup) (f : α → Fin n × Fin n),
      (∀ a ∈ l, (f a).1 ≠ (f a).2) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b →
        (f a).1 ≠ (f b).1 ∧ (f a).1 ≠ (f b).2 ∧ (f a).2 ≠ (f b).1 ∧ (f a).2 ≠ (f b).2) →
      (edgeVerts (l.map f)).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | a :: as, hnd, f, hne, hdisj => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, edgeVerts, List.flatMap_cons]
    apply nodup_append_helper
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact hne a (List.mem_cons_self ..)
    · exact edgeVerts_map_nodup hnd.2 f
        (fun x hx => hne x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    · intro x hxa hxs
      rcases mem_edgeVerts_iff.mp hxs with ⟨e, he, h | h⟩ <;>
        rcases List.mem_map.mp he with ⟨b, hb, rfl⟩ <;>
        (have hab : a ≠ b := fun h' => hnd.1 (h' ▸ hb);
         have hd := hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab;
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa)
      · rcases hxa with rfl | rfl
        · exact hd.1 h
        · exact hd.2.2.1 h
      · rcases hxa with rfl | rfl
        · exact hd.2.1 h
        · exact hd.2.2.2 h

/-! ### Explicit Graph Families for Tightness and Separations -/

/-- Complete graph `K_n`. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := u ≠ v
  loopless _ h := h rfl
  symm h := h.symm
  decAdj := fun _ _ => inferInstance

/-- Path graph `P_n`. -/
def pathGraph (n : Nat) : SimpleGraph n where
  adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  loopless _ h := by omega
  symm h := h.elim Or.inr Or.inl
  decAdj := fun _ _ => inferInstance

/-- Cycle graph `C_n` (for `n ≥ 3`). -/
def cycleGraph (n : Nat) : SimpleGraph n where
  adj u v := u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)
  loopless _ h := h.1 rfl
  symm h := ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
  decAdj := fun _ _ => inferInstance

/-- Disjoint union of `⌊n/2⌋` isolated edges plus isolated vertices. -/
def disjointK2 (n : Nat) : SimpleGraph n where
  adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  loopless _ h := h.1 rfl
  symm h := ⟨h.1.symm, h.2.symm⟩
  decAdj := fun _ _ => inferInstance

/-- Disjoint union of `⌊n/3⌋` paths `P_3` plus isolated vertices. -/
def disjointP3 (n : Nat) : SimpleGraph n where
  adj u v := u.val / 3 = v.val / 3 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  loopless _ h := by omega
  symm h := ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
  decAdj := fun _ _ => inferInstance

/-- Universal apex join `K_1 ∨ H` on `Fin (n + 1)` with apex `0`. -/
def apexJoin {n : Nat} (H : SimpleGraph n) : SimpleGraph (n + 1) where
  adj u v :=
    if h : 0 < u.val ∧ 0 < v.val then H.adj ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩
    else u.val ≠ v.val ∧ (u.val = 0 ∨ v.val = 0)
  loopless u := by
    by_cases h : 0 < u.val
    · simp [h, H.loopless]
    · simp [h]
  symm := by
    intro u v h
    by_cases hu : 0 < u.val <;> by_cases hv : 0 < v.val
    · simp only [hu, hv, and_self, dite_true] at h ⊢
      exact H.symm h
    · simp only [hu, hv, and_false, dite_false] at h ⊢
      exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
    · simp only [hu, hv, false_and, dite_false] at h ⊢
      exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
    · simp only [hu, hv, and_self, dite_false] at h ⊢
      exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
  decAdj := fun _ _ =>
    letI := H.decAdj
    inferInstance

/-- Clique `K_k` with two pendant leaves attached to every clique vertex (`3*k` vertices). -/
def twinLeafClique (k : Nat) : SimpleGraph (3 * k) where
  adj u v := u ≠ v ∧
    ((u.val < k ∧ v.val < k) ∨
     (u.val < k ∧ (v.val = k + 2 * u.val ∨ v.val = k + 2 * u.val + 1)) ∨
     (v.val < k ∧ (u.val = k + 2 * v.val ∨ u.val = k + 2 * v.val + 1)))
  loopless _ h := h.1 rfl
  symm := by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  decAdj := fun _ _ => inferInstance

/-! ### Exact Values on Tightness and Separation Witnesses -/

theorem beta_disjointK2_exact (n : Nat) :
    betaStar (disjointK2 n) = n / 2 ∧
    betaCn (disjointK2 n) = n / 2 ∧
    betaOn (disjointK2 n) = n / 2 ∧
    beta1 (disjointK2 n) = n / 2 ∧
    betaEIR (disjointK2 n) = 0 ∧
    betaVIR (disjointK2 n) = 0 := by
  let M : List (Fin n × Fin n) :=
    (List.finRange (n / 2)).map (fun i => (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))
  have hM : IsMatching (disjointK2 n) M := by
    constructor
    · intro e he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      refine ⟨?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    · apply edgeVerts_map_nodup (List.nodup_finRange (n / 2))
      · intro i _; simp [Fin.ext_iff]
      · intro i _ j _ hij
        have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
  have hlen : M.length = n / 2 := by simp [M]
  have hMind : IsInducedMatching (disjointK2 n) M := by
    apply isInducedMatching_of_mem hM
    intro e₁ he₁ e₂ he₂ hne
    rcases List.mem_map.mp he₁ with ⟨a, _, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨b, _, rfl⟩
    have hab : a.val ≠ b.val := fun h => hne (by rw [Fin.ext h])
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [disjointK2] at h <;> omega
  have hStar : n / 2 ≤ betaStar (disjointK2 n) := by
    have h := le_betaStar_of_exists hMind
    rwa [hlen] at h
  have hMcn : IsCnbrMatching (disjointK2 n) M := by
    apply triangle_free_isCnbr _ hM
    intro a b c hab hbc hac
    simp [disjointK2, Fin.ext_iff] at hab hbc hac
    omega
  have hCn : n / 2 ≤ betaCn (disjointK2 n) := by
    have h := le_betaCn_of_exists hMcn
    rwa [hlen] at h
  have hEIR0 : betaEIR (disjointK2 n) = 0 := by
    apply Nat.le_zero.mp
    apply betaEIR_le_of_forall
    intro L ⟨hL, hE⟩
    cases L with
    | nil => simp
    | cons e _ =>
      rcases hE e (List.mem_cons_self ..) with ⟨w, hw, hwe | hwe⟩
      · have hadj := hL.1 e (List.mem_cons_self ..)
        simp [disjointK2, Fin.ext_iff] at hadj hwe
        have hweq : w = e.2 := Fin.ext (by omega)
        exact False.elim (hw (hweq ▸ mem_edgeVerts_iff.mpr ⟨e, List.mem_cons_self .., Or.inr rfl⟩))
      · have hadj := hL.1 e (List.mem_cons_self ..)
        simp [disjointK2, Fin.ext_iff] at hadj hwe
        have hweq : w = e.1 := Fin.ext (by omega)
        exact False.elim (hw (hweq ▸ mem_edgeVerts_iff.mpr ⟨e, List.mem_cons_self .., Or.inl rfl⟩))
  have h1le := beta1_le_half (disjointK2 n)
  have h1 := betaStar_le_beta1 (disjointK2 n)
  have h2 := betaCn_le_betaOn (disjointK2 n)
  have h3 := betaOn_le_beta1 (disjointK2 n)
  have h4 := betaVIR_le_betaEIR (disjointK2 n)
  omega

theorem beta_completeGraph_exact {n : Nat} :
    (1 ≤ n → betaEIR (completeGraph n) = (n - 1) / 2) ∧
    betaVIR (completeGraph n) = 0 ∧
    (2 ≤ n → betaCn (completeGraph n) = 1) ∧
    (5 ≤ n → betaOn (completeGraph n) = 1) ∧
    (n = 4 → betaOn (completeGraph n) = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    let k := (n - 1) / 2
    let M : List (Fin n × Fin n) :=
      (List.finRange k).map (fun i => (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))
    have hM : IsMatching (completeGraph n) M := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        simp [completeGraph, Fin.ext_iff]
      · apply edgeVerts_map_nodup (List.nodup_finRange k)
        · intro i _; simp [Fin.ext_iff]
        · intro i _ j _ hij
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    have hMeir : IsEIRMatching (completeGraph n) M := by
      refine ⟨hM, fun e he => ?_⟩
      let w : Fin n := ⟨n - 1, by omega⟩
      refine ⟨w, ?_, Or.inl ?_⟩
      · intro hw
        rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
          rcases List.mem_map.mp he' with ⟨i, _, rfl⟩ <;>
          simp [w, Fin.ext_iff] at h <;> omega
      · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        simp [completeGraph, w, Fin.ext_iff]
        omega
    have hlo : (n - 1) / 2 ≤ betaEIR (completeGraph n) := by
      have h := le_betaEIR_of_exists hMeir
      have hlen : M.length = (n - 1) / 2 := by simp [M, k]
      rwa [hlen] at h
    have hhi := betaEIR_le_half_pred hn (completeGraph n)
    omega
  · apply Nat.le_zero.mp
    apply betaVIR_le_of_forall
    intro M ⟨hM, hV⟩
    cases M with
    | nil => simp
    | cons e _ =>
      rcases hV e (List.mem_cons_self ..) with ⟨w, hw, ⟨_, hu⟩ | ⟨_, hu⟩⟩
      · have hene := hM.edge_ne (List.mem_cons_self ..)
        have hw2 : w ≠ e.2 := fun h => hw (h ▸ mem_edgeVerts_iff.mpr ⟨e, List.mem_cons_self .., Or.inr rfl⟩)
        have hbad := hu e.2 (mem_edgeVerts_iff.mpr ⟨e, List.mem_cons_self .., Or.inr rfl⟩) hw2
        exact False.elim (hene hbad.symm)
      · have hene := hM.edge_ne (List.mem_cons_self ..)
        have hw1 : w ≠ e.1 := fun h => hw (h ▸ mem_edgeVerts_iff.mpr ⟨e, List.mem_cons_self .., Or.inl rfl⟩)
        have hbad := hu e.1 (mem_edgeVerts_iff.mpr ⟨e, List.mem_cons_self .., Or.inl rfl⟩) hw1
        exact False.elim (hene hbad)
  · intro hn
    let e0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hM1 : IsCnbrMatching (completeGraph n) [e0] := by
      refine ⟨⟨fun e he => ?_, ?_⟩, fun i j hij => ?_⟩
      · simp at he; subst he; simp [completeGraph, Fin.ext_iff, e0]
      · simp [edgeVerts, e0, Fin.ext_iff]
      · exact False.elim (hij (singleton_fin_eq i j))
    have closed_complete : ∀ w x : Fin n, closedAdj (completeGraph n) w x := by
      intro w x
      by_cases h : w = x
      · exact Or.inl h
      · exact Or.inr h
    have hlo : 1 ≤ betaCn (completeGraph n) := le_betaCn_of_exists hM1
    have hhi : betaCn (completeGraph n) ≤ 1 := by
      apply betaCn_le_of_forall
      intro M ⟨_, hC⟩
      by_cases hle : M.length ≤ 1
      · exact hle
      · exfalso
        have h01 : (⟨0, by omega⟩ : Fin M.length) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        exact hC ⟨0, by omega⟩ ⟨1, by omega⟩ h01 ⟨0, by omega⟩
          ⟨closed_complete _ _, closed_complete _ _, closed_complete _ _, closed_complete _ _⟩
    omega
  · intro hn
    let e0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hM1 : IsOnbrMatching (completeGraph n) [e0] := by
      refine ⟨⟨fun e he => ?_, ?_⟩, fun i j hij => ?_⟩
      · simp at he; subst he; simp [completeGraph, Fin.ext_iff, e0]
      · simp [edgeVerts, e0, Fin.ext_iff]
      · exact False.elim (hij (singleton_fin_eq i j))
    have hlo : 1 ≤ betaOn (completeGraph n) := le_betaOn_of_exists hM1
    have hhi : betaOn (completeGraph n) ≤ 1 := by
      apply betaOn_le_of_forall
      intro M ⟨hM, hO⟩
      by_cases hle : M.length ≤ 1
      · exact hle
      · exfalso
        let M2 := [M.get ⟨0, by omega⟩, M.get ⟨1, by omega⟩]
        have hm0 := List.get_mem M ⟨0, by omega⟩
        have hm1 := List.get_mem M ⟨1, by omega⟩
        have h01 : (⟨0, by omega⟩ : Fin M.length) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        have hne : M.get ⟨0, by omega⟩ ≠ M.get ⟨1, by omega⟩ :=
          fun h => h01 (nodup_get_inj hM.nodup_edges _ _ h)
        have hdisj := hM.disjoint_endpoints hm0 hm1 hne
        have hnd4 : (edgeVerts M2).Nodup := by
          simp only [M2, edgeVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hM.edge_ne hm0, hdisj.1, hdisj.2.1⟩, ⟨hdisj.2.2.1, hdisj.2.2.2⟩, hM.edge_ne hm1⟩
        have hex : ∃ w : Fin n, w ∉ edgeVerts M2 := Classical.byContradiction fun hnone => by
          have hall : ∀ x ∈ List.finRange n, x ∈ edgeVerts M2 := fun x _ =>
            Classical.byContradiction fun hx => hnone ⟨x, hx⟩
          have hle := nodup_length_le_of_subset (List.nodup_finRange n) hall
          rw [List.length_finRange] at hle
          have hlen4 : (edgeVerts M2).length = 4 := by simp [M2, edgeVerts]
          omega
        rcases hex with ⟨w, hw⟩
        simp only [M2, edgeVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
        exact hO ⟨0, by omega⟩ ⟨1, by omega⟩ h01 w
          ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
    omega
  · rintro rfl
    let M : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
    have hM : IsMatching (completeGraph 4) M := by
      refine ⟨fun e he => ?_, by decide⟩
      rcases List.mem_cons.mp he with rfl | he
      · decide
      · simp at he; subst he; decide
    have hOn : IsOnbrMatching (completeGraph 4) M := isMatching_to_onbr_four hM
    have hlo : 2 ≤ betaOn (completeGraph 4) := le_betaOn_of_exists hOn
    have h1 := betaOn_le_beta1 (completeGraph 4)
    have h2 := beta1_le_half (completeGraph 4)
    omega

theorem betaVIR_disjointP3_exact (n : Nat) :
    betaVIR (disjointP3 n) = n / 3 := by
  let M : List (Fin n × Fin n) :=
    (List.finRange (n / 3)).map (fun i => (⟨3 * i.val, by omega⟩, ⟨3 * i.val + 1, by omega⟩))
  have hM : IsMatching (disjointP3 n) M := by
    constructor
    · intro e he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      refine ⟨?_, Or.inl ?_⟩ <;> simp <;> omega
    · apply edgeVerts_map_nodup (List.nodup_finRange (n / 3))
      · intro i _; simp [Fin.ext_iff]
      · intro i _ j _ hij
        have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
  have hV : IsVIRMatching (disjointP3 n) M := by
    refine ⟨hM, fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    let w : Fin n := ⟨3 * i.val + 2, by omega⟩
    refine ⟨w, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro hw
      rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
        rcases List.mem_map.mp he' with ⟨j, _, rfl⟩ <;>
        simp [w, Fin.ext_iff] at h <;> omega
    · simp [disjointP3, w]; omega
    · intro u hu hadj
      simp [disjointP3, w] at hadj
      rcases mem_edgeVerts_iff.mp hu with ⟨e', he', h | h⟩ <;>
        rcases List.mem_map.mp he' with ⟨j, _, rfl⟩
      · subst h; exfalso; simp at hadj; omega
      · subst h; apply Fin.ext; simp at hadj ⊢; omega
  have hlo : n / 3 ≤ betaVIR (disjointP3 n) := by
    have h := le_betaVIR_of_exists hV
    have hlen : M.length = n / 3 := by simp [M]
    rwa [hlen] at h
  have hhi := betaVIR_le_third (disjointP3 n)
  omega

private theorem apexJoin_betaCn_le_one {n : Nat} (H : SimpleGraph n) :
    betaCn (apexJoin H) ≤ 1 := by
  apply betaCn_le_of_forall
  intro M ⟨hM, hC⟩
  by_cases hle : M.length ≤ 1
  · exact hle
  · exfalso
    have h01 : (⟨0, by omega⟩ : Fin M.length) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    apply hC ⟨0, by omega⟩ ⟨1, by omega⟩ h01 ⟨0, Nat.zero_lt_succ n⟩
    have hc0 : ∀ x : Fin (n + 1), closedAdj (apexJoin H) ⟨0, Nat.zero_lt_succ n⟩ x := by
      intro x
      by_cases hx : x.val = 0
      · exact Or.inl (Fin.ext hx.symm)
      · right
        have h0x : 0 ≠ x.val := fun h => hx h.symm
        simp [apexJoin]
        exact h0x
    exact ⟨hc0 _, hc0 _, hc0 _, hc0 _⟩

private theorem apexJoin_betaOn_le_two {n : Nat} (H : SimpleGraph n) :
    betaOn (apexJoin H) ≤ 2 := by
  apply betaOn_le_of_forall
  intro M ⟨hM, hO⟩
  by_cases hle : M.length ≤ 2
  · exact hle
  · exfalso
    let i0 : Fin M.length := ⟨0, by omega⟩
    let i1 : Fin M.length := ⟨1, by omega⟩
    let i2 : Fin M.length := ⟨2, by omega⟩
    have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hne02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have hne12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    have not_apex_two : ∀ (a b : Fin M.length), a ≠ b →
        (M.get a).1 ≠ 0 → (M.get a).2 ≠ 0 → (M.get b).1 ≠ 0 → (M.get b).2 ≠ 0 → False := by
      intro a b hab ha1 ha2 hb1 hb2
      apply hO a b hab ⟨0, Nat.zero_lt_succ n⟩
      have hadj : ∀ x : Fin (n + 1), x ≠ 0 → (apexJoin H).adj ⟨0, Nat.zero_lt_succ n⟩ x := by
        intro x hx
        have hxv : 0 ≠ x.val := fun h => hx (Fin.ext h.symm)
        simp [apexJoin]
        exact hxv
      exact ⟨hadj _ ha1, hadj _ ha2, hadj _ hb1, hadj _ hb2⟩
    have hm0 := List.get_mem M i0
    have hm1 := List.get_mem M i1
    have hm2 := List.get_mem M i2
    have hd01 := hM.disjoint_endpoints hm0 hm1 (fun h => hne01 (nodup_get_inj hM.nodup_edges _ _ h))
    have hd02 := hM.disjoint_endpoints hm0 hm2 (fun h => hne02 (nodup_get_inj hM.nodup_edges _ _ h))
    have hd12 := hM.disjoint_endpoints hm1 hm2 (fun h => hne12 (nodup_get_inj hM.nodup_edges _ _ h))
    by_cases h0 : (M.get i0).1 = 0 ∨ (M.get i0).2 = 0
    · rcases h0 with h | h
      · exact not_apex_two i1 i2 hne12 (fun h' => hd01.1 (h.trans h'.symm))
          (fun h' => hd01.2.1 (h.trans h'.symm)) (fun h' => hd02.1 (h.trans h'.symm))
          (fun h' => hd02.2.1 (h.trans h'.symm))
      · exact not_apex_two i1 i2 hne12 (fun h' => hd01.2.2.1 (h.trans h'.symm))
          (fun h' => hd01.2.2.2 (h.trans h'.symm)) (fun h' => hd02.2.2.1 (h.trans h'.symm))
          (fun h' => hd02.2.2.2 (h.trans h'.symm))
    · have h0a : (M.get i0).1 ≠ 0 := fun h => h0 (Or.inl h)
      have h0b : (M.get i0).2 ≠ 0 := fun h => h0 (Or.inr h)
      by_cases h1 : (M.get i1).1 = 0 ∨ (M.get i1).2 = 0
      · rcases h1 with h | h
        · exact not_apex_two i0 i2 hne02 h0a h0b (fun h' => hd12.1 (h.trans h'.symm))
            (fun h' => hd12.2.1 (h.trans h'.symm))
        · exact not_apex_two i0 i2 hne02 h0a h0b (fun h' => hd12.2.2.1 (h.trans h'.symm))
            (fun h' => hd12.2.2.2 (h.trans h'.symm))
      · exact not_apex_two i0 i1 hne01 h0a h0b (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h))

/-- Unbounded separation: `K_1 ∨ k K_2` has `beta_cn ≤ 1`, `beta_on ≤ 2`, while `beta_* ≥ k` and `beta_eIR ≥ k`. -/
theorem apexJoin_disjointK2_separation (k : Nat) :
    let G := apexJoin (disjointK2 (2 * k))
    betaCn G ≤ 1 ∧ betaOn G ≤ 2 ∧ k ≤ betaStar G ∧ k ≤ betaEIR G := by
  intro G
  refine ⟨apexJoin_betaCn_le_one _, apexJoin_betaOn_le_two _, ?_, ?_⟩
  · let M : List (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
      (List.finRange k).map (fun i => (⟨2 * i.val + 1, by omega⟩, ⟨2 * i.val + 2, by omega⟩))
    have hM : IsMatching G M := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        simp [G, apexJoin, disjointK2, Fin.ext_iff]; omega
      · apply edgeVerts_map_nodup (List.nodup_finRange k)
        · intro i _; simp [Fin.ext_iff]
        · intro i _ j _ hij
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    have hMind : IsInducedMatching G M := by
      apply isInducedMatching_of_mem hM
      intro e₁ he₁ e₂ he₂ hne
      rcases List.mem_map.mp he₁ with ⟨a, _, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨b, _, rfl⟩
      have hab : a.val ≠ b.val := fun h => hne (by rw [Fin.ext h])
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
        simp [G, apexJoin, disjointK2, Fin.ext_iff] at h <;> omega
    have h := le_betaStar_of_exists hMind
    have hlen : M.length = k := by simp [M]
    rwa [hlen] at h
  · let M : List (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
      (List.finRange k).map (fun i => (⟨2 * i.val + 1, by omega⟩, ⟨2 * i.val + 2, by omega⟩))
    have hM : IsMatching G M := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        simp [G, apexJoin, disjointK2, Fin.ext_iff]; omega
      · apply edgeVerts_map_nodup (List.nodup_finRange k)
        · intro i _; simp [Fin.ext_iff]
        · intro i _ j _ hij
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    have hMeir : IsEIRMatching G M := by
      refine ⟨hM, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, Or.inl ?_⟩
      · intro hw
        rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
          rcases List.mem_map.mp he' with ⟨j, _, rfl⟩ <;>
          simp [Fin.ext_iff] at h
      · simp [G, apexJoin]
    have h := le_betaEIR_of_exists hMeir
    have hlen : M.length = k := by simp [M]
    rwa [hlen] at h

/-- Unbounded separation: `K_1 ∨ k P_3` has `beta_cn ≤ 1`, `beta_on ≤ 2`, while `beta_vIR ≥ k`. -/
theorem apexJoin_disjointP3_separation (k : Nat) :
    let G := apexJoin (disjointP3 (3 * k))
    betaCn G ≤ 1 ∧ betaOn G ≤ 2 ∧ k ≤ betaVIR G := by
  intro G
  refine ⟨apexJoin_betaCn_le_one _, apexJoin_betaOn_le_two _, ?_⟩
  let M : List (Fin (3 * k + 1) × Fin (3 * k + 1)) :=
    (List.finRange k).map (fun i => (⟨3 * i.val + 1, by omega⟩, ⟨3 * i.val + 2, by omega⟩))
  have hM : IsMatching G M := by
    constructor
    · intro e he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      simp [G, apexJoin, disjointP3]; omega
    · apply edgeVerts_map_nodup (List.nodup_finRange k)
      · intro i _; simp [Fin.ext_iff]
      · intro i _ j _ hij
        have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
  have hMvir : IsVIRMatching G M := by
    refine ⟨hM, fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    let w : Fin (3 * k + 1) := ⟨3 * i.val + 3, by omega⟩
    refine ⟨w, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro hw
      rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
        rcases List.mem_map.mp he' with ⟨j, _, rfl⟩ <;>
        simp [w, Fin.ext_iff] at h <;> omega
    · simp [G, apexJoin, disjointP3, w]; omega
    · intro u hu hadj
      rcases mem_edgeVerts_iff.mp hu with ⟨e', he', h | h⟩ <;>
        rcases List.mem_map.mp he' with ⟨j, _, rfl⟩
      · subst h
        exfalso
        simp [G, apexJoin, disjointP3, w] at hadj
        omega
      · subst h
        simp [G, apexJoin, disjointP3, w] at hadj
        apply Fin.ext
        dsimp only
        omega
  have h := le_betaVIR_of_exists hMvir
  have hlen : M.length = k := by simp [M]
  rwa [hlen] at h

/-- Unbounded separation: `twinLeafClique k` has `beta_* ≤ 1` while `beta_vIR ≥ k`. -/
theorem twinLeafClique_separation (k : Nat) :
    betaStar (twinLeafClique k) ≤ 1 ∧ k ≤ betaVIR (twinLeafClique k) := by
  constructor
  · apply betaStar_le_of_forall
    intro M ⟨hM, hInd⟩
    by_cases hle : M.length ≤ 1
    · exact hle
    · exfalso
      have hm0 := List.get_mem M ⟨0, by omega⟩
      have hm1 := List.get_mem M ⟨1, by omega⟩
      have h01 : (⟨0, by omega⟩ : Fin M.length) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hne : M.get ⟨0, by omega⟩ ≠ M.get ⟨1, by omega⟩ :=
        fun h => h01 (nodup_get_inj hM.nodup_edges _ _ h)
      have hdisj := hM.disjoint_endpoints hm0 hm1 hne
      have hind01 := hInd ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      have edge_has_core : ∀ e ∈ M, e.1.val < k ∨ e.2.val < k := by
        intro e he
        have hadj := hM.1 e he
        simp [twinLeafClique] at hadj
        rcases hadj.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      rcases edge_has_core _ hm0 with hc0 | hc0 <;> rcases edge_has_core _ hm1 with hc1 | hc1
      · exact hind01.1 ⟨hdisj.1, Or.inl ⟨hc0, hc1⟩⟩
      · exact hind01.2.1 ⟨hdisj.2.1, Or.inl ⟨hc0, hc1⟩⟩
      · exact hind01.2.2.1 ⟨hdisj.2.2.1, Or.inl ⟨hc0, hc1⟩⟩
      · exact hind01.2.2.2 ⟨hdisj.2.2.2, Or.inl ⟨hc0, hc1⟩⟩
  · let M : List (Fin (3 * k) × Fin (3 * k)) :=
      (List.finRange k).map (fun i => (⟨i.val, by omega⟩, ⟨k + 2 * i.val, by omega⟩))
    have hM : IsMatching (twinLeafClique k) M := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        refine ⟨by simp [Fin.ext_iff]; omega, Or.inr (Or.inl ⟨i.isLt, Or.inl rfl⟩)⟩
      · apply edgeVerts_map_nodup (List.nodup_finRange k)
        · intro i _; simp [Fin.ext_iff]; omega
        · intro i _ j _ hij
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    have hV : IsVIRMatching (twinLeafClique k) M := by
      refine ⟨hM, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      let w : Fin (3 * k) := ⟨k + 2 * i.val + 1, by omega⟩
      refine ⟨w, ?_, Or.inl ⟨?_, ?_⟩⟩
      · intro hw
        rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
          rcases List.mem_map.mp he' with ⟨j, _, rfl⟩ <;>
          simp [w, Fin.ext_iff] at h <;> omega
      · refine ⟨by simp [w, Fin.ext_iff]; omega, Or.inr (Or.inr ⟨i.isLt, Or.inr (by simp [w])⟩)⟩
      · intro u hu hadj
        simp [twinLeafClique, w] at hadj
        rcases hadj.2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hu_eq⟩
        · omega
        · omega
        · rcases hu_eq with hu_eq | hu_eq <;> apply Fin.ext <;> simp at hu_eq ⊢ <;> omega
    have h := le_betaVIR_of_exists hV
    have hlen : M.length = k := by simp [M]
    rwa [hlen] at h

private theorem cycle4_adj_iff (u v : Fin 4) :
    (cycleGraph 4).adj u v ↔ u.val % 2 ≠ v.val % 2 := by
  have hu := u.isLt
  have hv := v.isLt
  simp only [cycleGraph]
  omega

private theorem cycle5_adj_iff (u v : Fin 5) :
    (cycleGraph 5).adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) := by
  have hu := u.isLt
  have hv := v.isLt
  simp only [cycleGraph]
  omega

/-- Concrete small strict separations establishing the exact OP-1 poset. -/
theorem op1_concrete_separations :
    betaEIR (completeGraph 2) < beta1 (completeGraph 2) ∧
    betaVIR (completeGraph 3) < betaEIR (completeGraph 3) ∧
    betaCn (completeGraph 4) < betaOn (completeGraph 4) ∧
    betaOn (completeGraph 5) < beta1 (completeGraph 5) ∧
    betaEIR (pathGraph 4) < beta1 (pathGraph 4) ∧
    betaVIR (cycleGraph 5) < betaEIR (cycleGraph 5) ∧
    betaStar (cycleGraph 4) < betaCn (cycleGraph 4) := by
  have hk2 := beta_completeGraph_exact (n := 2)
  have hk3 := beta_completeGraph_exact (n := 3)
  have hk4 := beta_completeGraph_exact (n := 4)
  have hk5 := beta_completeGraph_exact (n := 5)
  have h1_K2 : 1 ≤ beta1 (completeGraph 2) := by
    have hm : IsMatching (completeGraph 2) [(0, 1)] := by
      refine ⟨fun e he => ?_, by decide⟩
      simp at he; subst he; decide
    exact le_beta1_of_exists hm
  have h1_K5 : 2 ≤ beta1 (completeGraph 5) := by
    have hm : IsMatching (completeGraph 5) [(0, 1), (2, 3)] := by
      refine ⟨fun e he => ?_, by decide⟩
      rcases List.mem_cons.mp he with rfl | he
      · decide
      · simp at he; subst he; decide
    exact le_beta1_of_exists hm
  have he_P4 : betaEIR (pathGraph 4) ≤ 1 := by
    have := betaEIR_le_half_pred (n := 4) (by omega) (pathGraph 4)
    omega
  have h1_P4 : 2 ≤ beta1 (pathGraph 4) := by
    have hm : IsMatching (pathGraph 4) [(0, 1), (2, 3)] := by
      refine ⟨fun e he => ?_, by decide⟩
      rcases List.mem_cons.mp he with rfl | he
      · decide
      · simp at he; subst he; decide
    exact le_beta1_of_exists hm
  have hv_C5 : betaVIR (cycleGraph 5) ≤ 1 := by
    have := betaVIR_le_third (cycleGraph 5)
    omega
  have he_C5 : 2 ≤ betaEIR (cycleGraph 5) := by
    have hm : IsEIRMatching (cycleGraph 5) [(0, 1), (2, 3)] := by
      refine ⟨⟨fun e he => ?_, by decide⟩, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · decide
        · simp at he; subst he; decide
      · refine ⟨4, by decide, ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · left; decide
        · simp at he; subst he; right; decide
    exact le_betaEIR_of_exists hm
  have hstar_C4 : betaStar (cycleGraph 4) ≤ 1 := by
    apply betaStar_le_of_forall
    intro M ⟨hM, hInd⟩
    by_cases hle : M.length ≤ 1
    · exact hle
    · exfalso
      let i0 : Fin M.length := ⟨0, by omega⟩
      let i1 : Fin M.length := ⟨1, by omega⟩
      have hm0 := List.get_mem M i0
      have hm1 := List.get_mem M i1
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have hne : M.get i0 ≠ M.get i1 := fun h => h01 (nodup_get_inj hM.nodup_edges _ _ h)
      have hdisj := hM.disjoint_endpoints hm0 hm1 hne
      have hind := hInd i0 i1 h01
      have h4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (cycleGraph 4).adj a b → (cycleGraph 4).adj c d →
          ¬ (¬ (cycleGraph 4).adj a c ∧ ¬ (cycleGraph 4).adj a d ∧
             ¬ (cycleGraph 4).adj b c ∧ ¬ (cycleGraph 4).adj b d) := by
        intro a b c d _ _ _ _ _ _ hab hcd hc
        rw [cycle4_adj_iff] at hab hcd
        simp only [cycle4_adj_iff] at hc
        omega
      exact h4 _ _ _ _ (hM.edge_ne hm0) hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2
        (hM.edge_ne hm1) (hM.1 _ hm0) (hM.1 _ hm1) hind
  have hcn_C4 : 2 ≤ betaCn (cycleGraph 4) := by
    have hM : IsMatching (cycleGraph 4) [(0, 1), (2, 3)] := by
      refine ⟨fun e he => ?_, by decide⟩
      rcases List.mem_cons.mp he with rfl | he
      · decide
      · simp at he; subst he; decide
    have hCn : IsCnbrMatching (cycleGraph 4) [(0, 1), (2, 3)] := by
      apply triangle_free_isCnbr _ hM
      intro a b c hab hbc hac
      rw [cycle4_adj_iff] at hab hbc hac
      omega
    exact le_betaCn_of_exists hCn
  have hv3 : betaVIR (completeGraph 3) = 0 := hk3.2.1
  have he3 : betaEIR (completeGraph 3) = 1 := hk3.1 (by omega)
  have he2 : betaEIR (completeGraph 2) = 0 := hk2.1 (by omega)
  have hcn4 : betaCn (completeGraph 4) = 1 := hk4.2.2.1 (by omega)
  have hon4 : betaOn (completeGraph 4) = 2 := hk4.2.2.2.2 rfl
  have hon5 : betaOn (completeGraph 5) = 1 := hk5.2.2.2.1 (by omega)
  omega

/-! ## 4. OP-4: Exact Nordhaus-Gaddum Inequalities for `cnbr` and `onbr` -/

/-- Witness family `W_n` for `n ≥ 4`, achieving `betaCn = betaOn = ⌊n/2⌋` in both `G` and `G^c`. -/
def witnessCnOn (n : Nat) : SimpleGraph n :=
  if n = 4 then pathGraph n
  else if n = 5 then cycleGraph n
  else
    { adj := fun u v =>
        (u.val < n / 2 ∧ n / 2 ≤ v.val ∧ v.val < 2 * (n / 2) ∧ u.val + n / 2 ≠ v.val) ∨
        (v.val < n / 2 ∧ n / 2 ≤ u.val ∧ u.val < 2 * (n / 2) ∧ v.val + n / 2 ≠ u.val) ∨
        (u.val < n / 2 ∧ v.val = 2 * (n / 2)) ∨
        (v.val < n / 2 ∧ u.val = 2 * (n / 2))
      loopless := by intro u h; omega
      symm := by
        intro u v h
        rcases h with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      decAdj := fun _ _ => inferInstance }

theorem witnessCnOn_exact {n : Nat} (hn : 4 ≤ n) :
    betaCn (witnessCnOn n) = n / 2 ∧
    betaCn (witnessCnOn n).compl = n / 2 ∧
    betaOn (witnessCnOn n) = n / 2 ∧
    betaOn (witnessCnOn n).compl = n / 2 := by
  by_cases hn4 : n = 4
  · subst hn4
    have hM1 : IsCnbrMatching (witnessCnOn 4) [(0, 1), (2, 3)] := by
      have hm : IsMatching (witnessCnOn 4) [(0, 1), (2, 3)] := by
        refine ⟨fun e he => ?_, by decide⟩
        rcases List.mem_cons.mp he with rfl | he
        · decide
        · simp at he; subst he; decide
      apply triangle_free_isCnbr _ hm
      intro a b c hab hbc hac
      change (pathGraph 4).adj a b at hab
      change (pathGraph 4).adj b c at hbc
      change (pathGraph 4).adj a c at hac
      simp only [pathGraph] at hab hbc hac
      omega
    have hM2 : IsCnbrMatching (witnessCnOn 4).compl [(0, 2), (1, 3)] := by
      have hm : IsMatching (witnessCnOn 4).compl [(0, 2), (1, 3)] := by
        refine ⟨fun e he => ?_, by decide⟩
        rcases List.mem_cons.mp he with rfl | he
        · decide
        · simp at he; subst he; decide
      apply triangle_free_isCnbr _ hm
      intro a b c hab hbc hac
      change a ≠ b ∧ ¬ (pathGraph 4).adj a b at hab
      change b ≠ c ∧ ¬ (pathGraph 4).adj b c at hbc
      change a ≠ c ∧ ¬ (pathGraph 4).adj a c at hac
      simp only [pathGraph] at hab hbc hac
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      omega
    have hlo1 : 2 ≤ betaCn (witnessCnOn 4) := le_betaCn_of_exists hM1
    have hlo2 : 2 ≤ betaCn (witnessCnOn 4).compl := le_betaCn_of_exists hM2
    have h1 := betaCn_le_betaOn (witnessCnOn 4)
    have h2 := betaOn_le_beta1 (witnessCnOn 4)
    have h3 := beta1_le_half (witnessCnOn 4)
    have h4 := betaCn_le_betaOn (witnessCnOn 4).compl
    have h5 := betaOn_le_beta1 (witnessCnOn 4).compl
    have h6 := beta1_le_half (witnessCnOn 4).compl
    omega
  · by_cases hn5 : n = 5
    · subst hn5
      have hM1 : IsCnbrMatching (witnessCnOn 5) [(0, 1), (2, 3)] := by
        have hm : IsMatching (witnessCnOn 5) [(0, 1), (2, 3)] := by
          refine ⟨fun e he => ?_, by decide⟩
          rcases List.mem_cons.mp he with rfl | he
          · decide
          · simp at he; subst he; decide
        apply triangle_free_isCnbr _ hm
        intro a b c hab hbc hac
        change (cycleGraph 5).adj a b at hab
        change (cycleGraph 5).adj b c at hbc
        change (cycleGraph 5).adj a c at hac
        rw [cycle5_adj_iff] at hab hbc hac
        omega
      have hM2 : IsCnbrMatching (witnessCnOn 5).compl [(0, 2), (1, 3)] := by
        have hm : IsMatching (witnessCnOn 5).compl [(0, 2), (1, 3)] := by
          refine ⟨fun e he => ?_, by decide⟩
          rcases List.mem_cons.mp he with rfl | he
          · decide
          · simp at he; subst he; decide
        apply triangle_free_isCnbr _ hm
        intro a b c hab hbc hac
        change _ ∧ ¬ (cycleGraph 5).adj a b at hab
        change _ ∧ ¬ (cycleGraph 5).adj b c at hbc
        change _ ∧ ¬ (cycleGraph 5).adj a c at hac
        rw [cycle5_adj_iff] at hab hbc hac
        have ha := a.isLt
        have hb := b.isLt
        have hc := c.isLt
        omega
      have hlo1 : 2 ≤ betaCn (witnessCnOn 5) := le_betaCn_of_exists hM1
      have hlo2 : 2 ≤ betaCn (witnessCnOn 5).compl := le_betaCn_of_exists hM2
      have h1 := betaCn_le_betaOn (witnessCnOn 5)
      have h2 := betaOn_le_beta1 (witnessCnOn 5)
      have h3 := beta1_le_half (witnessCnOn 5)
      have h4 := betaCn_le_betaOn (witnessCnOn 5).compl
      have h5 := betaOn_le_beta1 (witnessCnOn 5).compl
      have h6 := beta1_le_half (witnessCnOn 5).compl
      omega
    · have hm_ge : 3 ≤ n / 2 := by omega
      let m := n / 2
      let M1 : List (Fin n × Fin n) :=
        (List.finRange m).map (fun i => (⟨i.val, by omega⟩, ⟨m + (i.val + 1) % m, by
          have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩))
      have hM1 : IsMatching (witnessCnOn n) M1 := by
        constructor
        · intro e he
          rcases List.mem_map.mp he with ⟨i, _, rfl⟩
          simp only [witnessCnOn, hn4, hn5, ite_false]
          left
          refine ⟨i.isLt, by omega, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega, ?_⟩
          have h1 : i.val < m := i.isLt
          have h2 : (i.val + 1) % m = (if i.val + 1 < m then i.val + 1 else 0) := by
            by_cases hlt : i.val + 1 < m
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · have : i.val + 1 = m := by omega
              simp [this, Nat.mod_self]
          intro heq
          rw [h2] at heq
          split at heq <;> omega
        · apply edgeVerts_map_nodup (List.nodup_finRange m)
          · intro i _; simp [Fin.ext_iff]; omega
          · intro i _ j _ hij
            have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have hi := i.isLt
            have hj := j.isLt
            have hmi : (i.val + 1) % m < m := Nat.mod_lt _ (by omega)
            have hmj : (j.val + 1) % m < m := Nat.mod_lt _ (by omega)
            have hmod_ne : (i.val + 1) % m ≠ (j.val + 1) % m := by
              intro hcon
              by_cases h1 : i.val + 1 < m <;> by_cases h2 : j.val + 1 < m
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcon; omega
              · have : j.val + 1 = m := by omega
                rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hcon; omega
              · have : i.val + 1 = m := by omega
                rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hcon; omega
              · omega
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff]
            · omega
            · omega
            · omega
            · exact hmod_ne
      have htf : ∀ a b c : Fin n, (witnessCnOn n).adj a b → (witnessCnOn n).adj b c →
          ¬ (witnessCnOn n).adj a c := by
        have side : ∀ u v : Fin n, (witnessCnOn n).adj u v →
            (u.val < n / 2 ∧ n / 2 ≤ v.val) ∨ (v.val < n / 2 ∧ n / 2 ≤ u.val) := by
          intro u v huv
          simp only [witnessCnOn, hn4, hn5, ite_false] at huv
          rcases huv with h | h | h | h
          · left; exact ⟨h.1, h.2.1⟩
          · right; exact ⟨h.1, h.2.1⟩
          · left; omega
          · right; omega
        intro a b c hab hbc hac
        rcases side a b hab with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
          rcases side b c hbc with ⟨hb', hc⟩ | ⟨hc, hb'⟩ <;>
          rcases side a c hac with ⟨ha', hc'⟩ | ⟨hc', ha'⟩ <;>
          omega
      have hCn1 : IsCnbrMatching (witnessCnOn n) M1 := triangle_free_isCnbr htf hM1
      let M2 : List (Fin n × Fin n) :=
        (List.finRange m).map (fun i => (⟨i.val, by omega⟩, ⟨n / 2 + i.val, by omega⟩))
      have hM2 : IsMatching (witnessCnOn n).compl M2 := by
        constructor
        · intro e he
          rcases List.mem_map.mp he with ⟨i, _, rfl⟩
          have hi := i.isLt
          change (⟨i.val, by omega⟩ : Fin n) ≠ ⟨n / 2 + i.val, by omega⟩ ∧
            ¬ (witnessCnOn n).adj ⟨i.val, by omega⟩ ⟨n / 2 + i.val, by omega⟩
          refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
          intro hadj
          simp only [witnessCnOn, hn4, hn5, ite_false] at hadj
          rcases hadj with h | h | h | h <;> omega
        · apply edgeVerts_map_nodup (List.nodup_finRange m)
          · intro i _; simp [Fin.ext_iff]; omega
          · intro i _ j _ hij
            have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
      have hCn2 : IsCnbrMatching (witnessCnOn n).compl M2 := by
        have w_adj : ∀ u v : Fin n,
            ((u.val < n / 2 ∧ n / 2 ≤ v.val ∧ v.val < 2 * (n / 2) ∧ u.val + n / 2 ≠ v.val) ∨
             (v.val < n / 2 ∧ n / 2 ≤ u.val ∧ u.val < 2 * (n / 2) ∧ v.val + n / 2 ≠ u.val) ∨
             (v.val < n / 2 ∧ u.val = 2 * (n / 2))) →
            (witnessCnOn n).adj u v := by
          intro u v huv
          simp only [witnessCnOn, hn4, hn5, ite_false]
          rcases huv with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
        apply isCnbrMatching_of_mem hM2
        intro e₁ he₁ e₂ he₂ hne w hc
        rcases List.mem_map.mp he₁ with ⟨a, _, rfl⟩
        rcases List.mem_map.mp he₂ with ⟨b, _, rfl⟩
        have hab : a.val ≠ b.val := fun h => hne (by rw [Fin.ext h])
        have ha : a.val < n / 2 := a.isLt
        have hb : b.val < n / 2 := b.isLt
        rcases hc with ⟨hc1, hc2, hc3, hc4⟩
        dsimp only at hc1 hc2 hc3 hc4
        by_cases hw1 : w.val < n / 2
        · by_cases hwa : w.val = a.val
          · rcases hc4 with h4 | ⟨_, h4⟩
            · have := congrArg Fin.val h4; simp at this; omega
            · exact h4 (w_adj _ _ (Or.inl ⟨hw1, by simp, by simp; omega, by simp; omega⟩))
          · rcases hc2 with h2 | ⟨_, h2⟩
            · have := congrArg Fin.val h2; simp at this; omega
            · exact h2 (w_adj _ _ (Or.inl ⟨hw1, by simp, by simp; omega, by simp; omega⟩))
        · by_cases hw2 : w.val < 2 * (n / 2)
          · by_cases hwb : w.val = n / 2 + a.val
            · rcases hc3 with h3 | ⟨_, h3⟩
              · have := congrArg Fin.val h3; simp at this; omega
              · exact h3 (w_adj _ _ (Or.inr (Or.inl ⟨hb, by omega, hw2, by dsimp only; omega⟩)))
            · rcases hc1 with h1 | ⟨_, h1⟩
              · have := congrArg Fin.val h1; simp at this; omega
              · exact h1 (w_adj _ _ (Or.inr (Or.inl ⟨ha, by omega, hw2, by dsimp only; omega⟩)))
          · rcases hc1 with h1 | ⟨_, h1⟩
            · have := congrArg Fin.val h1; simp at this; omega
            · exact h1 (w_adj _ _ (Or.inr (Or.inr ⟨ha, by omega⟩)))
      have hlo1 : m ≤ betaCn (witnessCnOn n) := by
        have h := le_betaCn_of_exists hCn1
        have hlen1 : M1.length = m := by simp [M1]
        rwa [hlen1] at h
      have hlo2 : m ≤ betaCn (witnessCnOn n).compl := by
        have h := le_betaCn_of_exists hCn2
        have hlen2 : M2.length = m := by simp [M2]
        rwa [hlen2] at h
      have h1 := betaCn_le_betaOn (witnessCnOn n)
      have h2 := betaOn_le_beta1 (witnessCnOn n)
      have h3 := beta1_le_half (witnessCnOn n)
      have h4 := betaCn_le_betaOn (witnessCnOn n).compl
      have h5 := betaOn_le_beta1 (witnessCnOn n).compl
      have h6 := beta1_le_half (witnessCnOn n).compl
      omega

/-- Exact Nordhaus-Gaddum lower sum bound for `cnbr` (`n ≥ 2`) and `onbr` (`n ≥ 2`). -/
theorem cnbr_onbr_ng_sum_ge_one {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) :
    1 ≤ betaCn G + betaCn G.compl ∧ 1 ≤ betaOn G + betaOn G.compl := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hsum : 1 ≤ betaCn G + betaCn G.compl := by
    by_cases hadj : G.adj u v
    · have hM : IsCnbrMatching G [(u, v)] := by
        refine ⟨⟨fun e he => ?_, ?_⟩, fun i j hij => ?_⟩
        · simp at he; subst he; exact hadj
        · simp [edgeVerts, huv]
        · exact False.elim (hij (singleton_fin_eq i j))
      have h1 := le_betaCn_of_exists hM
      simp at h1; omega
    · have hM : IsCnbrMatching G.compl [(u, v)] := by
        refine ⟨⟨fun e he => ?_, ?_⟩, fun i j hij => ?_⟩
        · simp at he; subst he; exact ⟨huv, hadj⟩
        · simp [edgeVerts, huv]
        · exact False.elim (hij (singleton_fin_eq i j))
      have h1 := le_betaCn_of_exists hM
      simp at h1; omega
  have hc1 := betaCn_le_betaOn G
  have hc2 := betaCn_le_betaOn G.compl
  omega

/-- Sporadic `n = 4` `onbr` Nordhaus-Gaddum lower sum bound: `beta_on(G) + beta_on(G^c) ≥ 2`. -/
theorem onbr_ng_sum_four_sporadic (G : SimpleGraph 4) :
    2 ≤ betaOn G + betaOn G.compl := by
  by_cases hG : ∃ u v : Fin 4, G.adj u v
  · by_cases hGc : ∃ u v : Fin 4, G.compl.adj u v
    · rcases hG with ⟨u, v, huv⟩
      rcases hGc with ⟨u', v', huv'⟩
      have h1 : 1 ≤ betaOn G := by
        have hm : IsOnbrMatching G [(u, v)] := by
          refine ⟨⟨fun e he => ?_, ?_⟩, fun i j hij => ?_⟩
          · simp at he; subst he; exact huv
          · simp [edgeVerts, G.ne_of_adj huv]
          · exact False.elim (hij (singleton_fin_eq i j))
        have h := le_betaOn_of_exists hm
        simp at h; exact h
      have h2 : 1 ≤ betaOn G.compl := by
        have hm : IsOnbrMatching G.compl [(u', v')] := by
          refine ⟨⟨fun e he => ?_, ?_⟩, fun i j hij => ?_⟩
          · simp at he; subst he; exact huv'
          · simp [edgeVerts, G.compl.ne_of_adj huv']
          · exact False.elim (hij (singleton_fin_eq i j))
        have h := le_betaOn_of_exists hm
        simp at h; exact h
      omega
    · have hall : ∀ u v : Fin 4, u ≠ v → G.adj u v := fun u v hne =>
        Classical.byContradiction fun hnot => hGc ⟨u, v, hne, hnot⟩
      have hm : IsOnbrMatching G [(0, 1), (2, 3)] := by
        apply isMatching_to_onbr_four
        refine ⟨fun e he => ?_, by decide⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hall 0 1 (by decide)
        · simp at he; subst he; exact hall 2 3 (by decide)
      have h1 := le_betaOn_of_exists hm
      simp at h1; omega
  · have hall : ∀ u v : Fin 4, u ≠ v → G.compl.adj u v := fun u v hne =>
      ⟨hne, fun hadj => hG ⟨u, v, hadj⟩⟩
    have hm : IsOnbrMatching G.compl [(0, 1), (2, 3)] := by
      apply isMatching_to_onbr_four
      refine ⟨fun e he => ?_, by decide⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hall 0 1 (by decide)
      · simp at he; subst he; exact hall 2 3 (by decide)
    have h2 := le_betaOn_of_exists hm
    simp at h2; omega

/-- Complete OP-4 Nordhaus-Gaddum theorem for `cnbr` and `onbr` across all `n`. -/
theorem cnbr_onbr_nordhaus_gaddum_exact :
    (∀ (n : Nat) (G : SimpleGraph n),
      betaCn G + betaCn G.compl ≤ 2 * (n / 2) ∧
      betaCn G * betaCn G.compl ≤ (n / 2) * (n / 2) ∧
      betaOn G + betaOn G.compl ≤ 2 * (n / 2) ∧
      betaOn G * betaOn G.compl ≤ (n / 2) * (n / 2)) ∧
    (∀ (G : SimpleGraph 3),
      betaCn G + betaCn G.compl ≤ 2 ∧ betaCn G * betaCn G.compl ≤ 1 ∧
      betaOn G + betaOn G.compl ≤ 2 ∧ betaOn G * betaOn G.compl ≤ 1) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ G : SimpleGraph n,
      1 ≤ betaCn G + betaCn G.compl ∧ 1 ≤ betaOn G + betaOn G.compl) ∧
    (∀ G : SimpleGraph 4, 2 ≤ betaOn G + betaOn G.compl) ∧
    (∀ {n : Nat}, 4 ≤ n →
      betaCn (witnessCnOn n) + betaCn (witnessCnOn n).compl = 2 * (n / 2) ∧
      betaCn (witnessCnOn n) * betaCn (witnessCnOn n).compl = (n / 2) * (n / 2) ∧
      betaOn (witnessCnOn n) + betaOn (witnessCnOn n).compl = 2 * (n / 2) ∧
      betaOn (witnessCnOn n) * betaOn (witnessCnOn n).compl = (n / 2) * (n / 2)) := by
  refine ⟨?_, ?_, ?_, onbr_ng_sum_four_sporadic, ?_⟩
  · intro n G
    have h1 := betaCn_le_betaOn G
    have h2 := betaOn_le_beta1 G
    have h3 := beta1_le_half G
    have h4 := betaCn_le_betaOn G.compl
    have h5 := betaOn_le_beta1 G.compl
    have h6 := beta1_le_half G.compl
    have ha : betaCn G ≤ n / 2 := by omega
    have hb : betaCn G.compl ≤ n / 2 := by omega
    have hc : betaOn G ≤ n / 2 := by omega
    have hd : betaOn G.compl ≤ n / 2 := by omega
    refine ⟨by omega, Nat.mul_le_mul ha hb, by omega, Nat.mul_le_mul hc hd⟩
  · intro G
    have h1 := betaCn_le_betaOn G
    have h2 := betaOn_le_beta1 G
    have h3 := beta1_le_half G
    have h4 := betaCn_le_betaOn G.compl
    have h5 := betaOn_le_beta1 G.compl
    have h6 := beta1_le_half G.compl
    have ha : betaCn G ≤ 1 := by omega
    have hb : betaCn G.compl ≤ 1 := by omega
    have hc : betaOn G ≤ 1 := by omega
    have hd : betaOn G.compl ≤ 1 := by omega
    refine ⟨by omega, Nat.mul_le_mul ha hb, by omega, Nat.mul_le_mul hc hd⟩
  · intro n hn G
    exact cnbr_onbr_ng_sum_ge_one hn G
  · intro n hn
    rcases witnessCnOn_exact hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ⟨by omega, rfl, by omega, rfl⟩

/-! ## 5. OP-4: Exact Nordhaus-Gaddum Inequalities for `eIR` -/

theorem eIR_n_le_two {n : Nat} (hn : n ≤ 2) (G : SimpleGraph n) : betaEIR G = 0 := by
  cases n with
  | zero => exact betaEIR_zero_of_zero G
  | succ m =>
    have h := betaEIR_le_half_pred (by omega) G
    omega

private def findNbr {n : Nat} (H : SimpleGraph n) (x : Fin n) : List (Fin n) → Option (Fin n)
  | [] => none
  | y :: ys => if H.adj x y then some y else findNbr H x ys

private theorem findNbr_some {n : Nat} {H : SimpleGraph n} {x y : Fin n} :
    ∀ {l : List (Fin n)}, findNbr H x l = some y → y ∈ l ∧ H.adj x y
  | [], h => by simp [findNbr] at h
  | a :: as, h => by
    unfold findNbr at h
    split at h
    · next hadj =>
      cases h
      exact ⟨List.mem_cons_self .., hadj⟩
    · have ih := findNbr_some h
      exact ⟨List.mem_cons_of_mem a ih.1, ih.2⟩

private theorem findNbr_none {n : Nat} {H : SimpleGraph n} {x : Fin n} :
    ∀ {l : List (Fin n)}, findNbr H x l = none → ∀ y ∈ l, ¬ H.adj x y
  | [], _ => fun _ hm => nomatch hm
  | a :: as, h => by
    unfold findNbr at h
    split at h
    · simp at h
    · next hnot =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hnot
      · exact findNbr_none h y hmem

private theorem erase_nodup_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {a : α} : ∀ {l : List α}, l.Nodup → (l.erase a).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      exact hnd.2
    · have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm hax)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, erase_nodup_of_nodup hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_of_mem_erase hmem)

private theorem not_mem_erase_self_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {a : α} : ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _ => fun h => nomatch h
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      exact hnd.1
    · have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm hax)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      intro hmem
      rcases hmem with rfl | hmem
      · exact hax rfl
      · exact not_mem_erase_self_of_nodup hnd.2 hmem

/-- Greedy maximal matching on `Z : List (Fin n)` returning `(M_Z, leftover)`. -/
private def greedyMaximalMatching {n : Nat} (H : SimpleGraph n) :
    List (Fin n) → List (Fin n × Fin n) × List (Fin n)
  | [] => ([], [])
  | x :: xs =>
    match _h : findNbr H x xs with
    | none =>
      let res := greedyMaximalMatching H xs
      (res.1, x :: res.2)
    | some y =>
      let res := greedyMaximalMatching H (xs.erase y)
      ((x, y) :: res.1, res.2)
termination_by l => l.length
decreasing_by
  · simp_wf
  · simp_wf
    have hy := (findNbr_some (by assumption)).1
    have hel := erase_length_of_mem hy
    omega

private theorem greedyMaximalMatching_spec {n : Nat} (H : SimpleGraph n) :
    ∀ (l : List (Fin n)), l.Nodup →
      let res := greedyMaximalMatching H l
      IsMatching H res.1 ∧
      res.2.Nodup ∧
      (∀ v ∈ edgeVerts res.1, v ∈ l) ∧
      (∀ v ∈ res.2, v ∈ l) ∧
      (∀ v ∈ edgeVerts res.1, v ∉ res.2) ∧
      2 * res.1.length + res.2.length = l.length ∧
      (∀ u ∈ res.2, ∀ v ∈ res.2, u ≠ v → ¬ H.adj u v)
  | [], _ => by
    simp [greedyMaximalMatching, IsMatching.nil, edgeVerts]
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    unfold greedyMaximalMatching
    split
    · next hnone =>
      have ih := greedyMaximalMatching_spec H xs hnd.2
      dsimp only at ih ⊢
      rcases ih with ⟨hM, hndI, hsubM, hsubI, hdisj, hlen, hindep⟩
      have hxM : x ∉ edgeVerts (greedyMaximalMatching H xs).1 := fun hm => hnd.1 (hsubM x hm)
      refine ⟨hM, (List.nodup_cons).mpr ⟨fun hm => hnd.1 (hsubI x hm), hndI⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact List.mem_cons_of_mem x (hsubM v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (hsubI v hv')
      · intro v hv hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hxM hv
        · exact hdisj v hv hm'
      · simp only [List.length_cons] at hlen ⊢; omega
      · intro u hu v hv huv
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact findNbr_none hnone v (hsubI v hv')
        · exact fun hadj => findNbr_none hnone u (hsubI u hu') (H.symm hadj)
        · exact hindep u hu' v hv' huv
    · next y hsome =>
      have hy_mem := (findNbr_some hsome).1
      have hxy_adj := (findNbr_some hsome).2
      have hnd_er := erase_nodup_of_nodup (a := y) hnd.2
      have ih := greedyMaximalMatching_spec H (xs.erase y) hnd_er
      dsimp only at ih ⊢
      rcases ih with ⟨hM, hndI, hsubM, hsubI, hdisj, hlen, hindep⟩
      have hsub_xs : ∀ v ∈ xs.erase y, v ∈ xs := fun _ hv => List.mem_of_mem_erase hv
      have hne_xy : x ≠ y := H.ne_of_adj hxy_adj
      have hx_er : x ∉ edgeVerts (greedyMaximalMatching H (xs.erase y)).1 :=
        fun hm => hnd.1 (hsub_xs x (hsubM x hm))
      have hy_er : y ∉ edgeVerts (greedyMaximalMatching H (xs.erase y)).1 :=
        fun hm => not_mem_erase_self_of_nodup hnd.2 (hsubM y hm)
      have hx_I : x ∉ (greedyMaximalMatching H (xs.erase y)).2 :=
        fun hm => hnd.1 (hsub_xs x (hsubI x hm))
      have hy_I : y ∉ (greedyMaximalMatching H (xs.erase y)).2 :=
        fun hm => not_mem_erase_self_of_nodup hnd.2 (hsubI y hm)
      have hM' : IsMatching H ((x, y) :: (greedyMaximalMatching H (xs.erase y)).1) := by
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hxy_adj
          · exact hM.1 e he'
        · simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨fun hm => ?_, hy_er, hM.2⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hne_xy rfl
          · exact hx_er hm'
      refine ⟨hM', hndI, ?_, ?_, ?_, ?_, hindep⟩
      · intro v hv
        simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x hy_mem
        · exact List.mem_cons_of_mem x (hsub_xs v (hsubM v hv'))
      · intro v hv
        exact List.mem_cons_of_mem x (hsub_xs v (hsubI v hv))
      · intro v hv hvI
        simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv'
        · exact hx_I hvI
        · exact hy_I hvI
        · exact hdisj v hv' hvI
      · have hel := erase_length_of_mem hy_mem
        simp only [List.length_cons] at hlen ⊢
        omega
termination_by l => l.length
decreasing_by
  · simp_wf
  · simp_wf
    have hy := (findNbr_some (by assumption)).1
    have hel := erase_length_of_mem hy
    omega

/-- Pair elements of `xs` and `ys` one-to-one, routing `G`-edges to left and `G^c`-edges to right. -/
private def pairLists {n : Nat} (G : SimpleGraph n) :
    List (Fin n) → List (Fin n) → List (Fin n × Fin n) × List (Fin n × Fin n)
  | x :: xs, y :: ys =>
    let rest := pairLists G xs ys
    if G.adj x y then ((x, y) :: rest.1, rest.2) else (rest.1, (x, y) :: rest.2)
  | _, _ => ([], [])

private theorem pairLists_spec {n : Nat} (G : SimpleGraph n) :
    ∀ (xs ys : List (Fin n)), xs.length = ys.length → xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, x ∉ ys) →
      let res := pairLists G xs ys
      IsMatching G res.1 ∧
      IsMatching G.compl res.2 ∧
      res.1.length + res.2.length = xs.length ∧
      (∀ e ∈ res.1, e.1 ∈ xs ∧ e.2 ∈ ys) ∧
      (∀ e ∈ res.2, e.1 ∈ xs ∧ e.2 ∈ ys) ∧
      (∀ v ∈ edgeVerts res.1, v ∈ xs ∨ v ∈ ys) ∧
      (∀ v ∈ edgeVerts res.2, v ∈ xs ∨ v ∈ ys) ∧
      (∀ v ∈ edgeVerts res.1, v ∉ edgeVerts res.2)
  | [], [], _, _, _, _ => by
    simp [pairLists, IsMatching.nil, edgeVerts]
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hndx, hndy, hdisj => by
    rw [List.nodup_cons] at hndx hndy
    simp only [List.length_cons] at hlen
    have hxy : x ≠ y := fun heq => hdisj x (List.mem_cons_self ..) (heq ▸ List.mem_cons_self ..)
    have hdisj' : ∀ a ∈ xs, a ∉ ys := fun a ha hy =>
      hdisj a (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem y hy)
    have ih := pairLists_spec G xs ys (by omega) hndx.2 hndy.2 hdisj'
    dsimp only at ih ⊢
    rcases ih with ⟨hM1, hM2, hsum, hs1, hs2, hv1, hv2, hdv⟩
    have hx_v1 : x ∉ edgeVerts (pairLists G xs ys).1 := fun hm => by
      rcases hv1 x hm with hx | hy
      · exact hndx.1 hx
      · exact hdisj x (List.mem_cons_self ..) (List.mem_cons_of_mem y hy)
    have hy_v1 : y ∉ edgeVerts (pairLists G xs ys).1 := fun hm => by
      rcases hv1 y hm with hx | hy
      · exact hdisj y (List.mem_cons_of_mem x hx) (List.mem_cons_self ..)
      · exact hndy.1 hy
    have hx_v2 : x ∉ edgeVerts (pairLists G xs ys).2 := fun hm => by
      rcases hv2 x hm with hx | hy
      · exact hndx.1 hx
      · exact hdisj x (List.mem_cons_self ..) (List.mem_cons_of_mem y hy)
    have hy_v2 : y ∉ edgeVerts (pairLists G xs ys).2 := fun hm => by
      rcases hv2 y hm with hx | hy
      · exact hdisj y (List.mem_cons_of_mem x hx) (List.mem_cons_self ..)
      · exact hndy.1 hy
    unfold pairLists
    split
    · next hadj =>
      have hM1' : IsMatching G ((x, y) :: (pairLists G xs ys).1) := by
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hadj
          · exact hM1.1 e he'
        · simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨fun hm => ?_, hy_v1, hM1.2⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hxy rfl
          · exact hx_v1 hm'
      refine ⟨hM1', hM2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hsum ⊢; omega
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · have h := hs1 e he'
          exact ⟨List.mem_cons_of_mem x h.1, List.mem_cons_of_mem y h.2⟩
      · intro e he
        have h := hs2 e he
        exact ⟨List.mem_cons_of_mem x h.1, List.mem_cons_of_mem y h.2⟩
      · intro v hv
        simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv'
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hv1 v hv' with hx | hy
          · exact Or.inl (List.mem_cons_of_mem x hx)
          · exact Or.inr (List.mem_cons_of_mem y hy)
      · intro v hv
        rcases hv2 v hv with hx | hy
        · exact Or.inl (List.mem_cons_of_mem x hx)
        · exact Or.inr (List.mem_cons_of_mem y hy)
      · intro v hv1' hv2'
        simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv1'
        rcases hv1' with rfl | rfl | hv'
        · exact hx_v2 hv2'
        · exact hy_v2 hv2'
        · exact hdv v hv' hv2'
    · next hnot =>
      have hM2' : IsMatching G.compl ((x, y) :: (pairLists G xs ys).2) := by
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hxy, hnot⟩
          · exact hM2.1 e he'
        · simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨fun hm => ?_, hy_v2, hM2.2⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hxy rfl
          · exact hx_v2 hm'
      refine ⟨hM1, hM2', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hsum ⊢; omega
      · intro e he
        have h := hs1 e he
        exact ⟨List.mem_cons_of_mem x h.1, List.mem_cons_of_mem y h.2⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · have h := hs2 e he'
          exact ⟨List.mem_cons_of_mem x h.1, List.mem_cons_of_mem y h.2⟩
      · intro v hv
        rcases hv1 v hv with hx | hy
        · exact Or.inl (List.mem_cons_of_mem x hx)
        · exact Or.inr (List.mem_cons_of_mem y hy)
      · intro v hv
        simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv'
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hv2 v hv' with hx | hy
          · exact Or.inl (List.mem_cons_of_mem x hx)
          · exact Or.inr (List.mem_cons_of_mem y hy)
      · intro v hv1' hv2'
        simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv2'
        rcases hv2' with rfl | rfl | hv'
        · exact hx_v1 hv1'
        · exact hy_v1 hv1'
        · exact hdv v hv1' hv'

private def makeCliqueMatch {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: makeCliqueMatch rest
  | _ => []

private theorem makeCliqueMatch_length {α : Type} :
    ∀ l : List α, (makeCliqueMatch l).length = l.length / 2
  | [] => by simp [makeCliqueMatch]
  | [_] => by simp [makeCliqueMatch]
  | _ :: _ :: rest => by
    simp [makeCliqueMatch, makeCliqueMatch_length rest]
    omega

private theorem makeCliqueMatch_mem {n : Nat} {G : SimpleGraph n} :
    ∀ {l : List (Fin n)}, l.Nodup → (∀ u ∈ l, ∀ v ∈ l, u ≠ v → G.adj u v) →
      IsMatching G (makeCliqueMatch l) ∧
      (∀ v ∈ edgeVerts (makeCliqueMatch l), v ∈ l)
  | [], _, _ => ⟨IsMatching.nil G, fun _ h => nomatch h⟩
  | [_], _, _ => ⟨IsMatching.nil G, fun _ h => nomatch h⟩
  | a :: b :: rest, hnd, hclique => by
    rw [List.nodup_cons] at hnd
    have hnd_b := hnd.2
    rw [List.nodup_cons] at hnd_b
    have ih := makeCliqueMatch_mem hnd_b.2 (fun u hu v hv huv =>
      hclique u (List.mem_cons_of_mem a (List.mem_cons_of_mem b hu))
        v (List.mem_cons_of_mem a (List.mem_cons_of_mem b hv)) huv)
    have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
    have ha_out : a ∉ edgeVerts (makeCliqueMatch rest) := fun hm =>
      hnd.1 (List.mem_cons_of_mem b (ih.2 a hm))
    have hb_out : b ∉ edgeVerts (makeCliqueMatch rest) := fun hm =>
      hnd_b.1 (ih.2 b hm)
    constructor
    · constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hclique a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..)) hab
        · exact ih.1.1 e he'
      · simp only [makeCliqueMatch, edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨fun hm => ?_, hb_out, ih.1.2⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hab rfl
        · exact ha_out hm'
    · intro v hv
      simp only [makeCliqueMatch, edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (ih.2 v hv'))

private theorem nodup_split_append {α : Type} :
    ∀ {l₁ l₂ : List α}, (l₁ ++ l₂).Nodup → l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂
  | [], _, h => ⟨List.nodup_nil, h, fun _ hm => nomatch hm⟩
  | a :: as, l₂, h => by
    rw [List.cons_append, List.nodup_cons] at h
    rcases nodup_split_append h.2 with ⟨h1, h2, hdisj⟩
    refine ⟨(List.nodup_cons).mpr ⟨fun hm => h.1 (List.mem_append.mpr (Or.inl hm)), h1⟩, h2, ?_⟩
    intro x hx hx2
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1 (List.mem_append.mpr (Or.inr hx2))
    · exact hdisj x hmem hx2

private theorem edgeVerts_append {n : Nat} (M₁ M₂ : List (Fin n × Fin n)) :
    edgeVerts (M₁ ++ M₂) = edgeVerts M₁ ++ edgeVerts M₂ :=
  List.flatMap_append

private theorem IsMatching.append {n : Nat} {G : SimpleGraph n} {M₁ M₂ : List (Fin n × Fin n)}
    (h1 : IsMatching G M₁) (h2 : IsMatching G M₂)
    (hdisj : ∀ x ∈ edgeVerts M₁, x ∉ edgeVerts M₂) :
    IsMatching G (M₁ ++ M₂) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp he with he1 | he2
    · exact h1.1 e he1
    · exact h2.1 e he2
  · rw [edgeVerts_append]
    exact nodup_append_helper h1.2 h2.2 hdisj

private theorem makeCliqueMatch_odd_unused {n : Nat} :
    ∀ {l : List (Fin n)}, l.Nodup → l.length % 2 = 1 → ∃ z ∈ l, z ∉ edgeVerts (makeCliqueMatch l)
  | [], _, h => by simp at h
  | [a], _, _ => ⟨a, List.mem_cons_self .., by simp [makeCliqueMatch, edgeVerts]⟩
  | a :: b :: rest, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hnd_b := hnd.2
    rw [List.nodup_cons] at hnd_b
    simp only [List.length_cons] at h
    rcases makeCliqueMatch_odd_unused hnd_b.2 (by omega) with ⟨z, hz, hz_out⟩
    have hza : z ≠ a := fun heq => hnd.1 (List.mem_cons_of_mem b (heq ▸ hz))
    have hzb : z ≠ b := fun heq => hnd_b.1 (heq ▸ hz)
    refine ⟨z, List.mem_cons_of_mem a (List.mem_cons_of_mem b hz), ?_⟩
    simp only [makeCliqueMatch, edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append,
      List.mem_cons, not_or]
    exact ⟨hza, hzb, hz_out⟩

private theorem eIR_ng_sum_lower_wlog {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n)
    (hAB :
      ((List.finRange n).filter (fun x => decide (x ≠ ⟨0, hn⟩) && decide (G.adj ⟨0, hn⟩ x))).length ≤
      ((List.finRange n).filter (fun x => decide (x ≠ ⟨0, hn⟩) && !decide (G.adj ⟨0, hn⟩ x))).length) :
    (n - 1) / 2 ≤ betaEIR G + betaEIR G.compl := by
  let w0 : Fin n := ⟨0, hn⟩
  let rem := (List.finRange n).filter (fun x => decide (x ≠ w0))
  have hnd_rem : rem.Nodup := (List.nodup_finRange n).filter _
  have hw0_not_rem : w0 ∉ rem := by
    intro hmem
    rw [List.mem_filter] at hmem
    simp at hmem
  have hrem_len : rem.length = n - 1 := by
    have hadd := filter_add_not_filter (fun x : Fin n => decide (x ≠ w0)) (List.finRange n)
    have hone : ((List.finRange n).filter (fun x => !decide (x ≠ w0))).length = 1 := by
      have hnd1 : ([w0] : List (Fin n)).Nodup := by simp
      have heq := filter_eq_of_subset_nodup hnd1 (List.nodup_finRange n) (p := fun x => !decide (x ≠ w0)) (by
        intro x
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and]
        by_cases hxw : x = w0 <;> simp [hxw])
      simp only [List.length_cons, List.length_nil] at heq
      exact heq.symm
    rw [List.length_finRange] at hadd
    change rem.length + ((List.finRange n).filter (fun x => !decide (x ≠ w0))).length = n at hadd
    omega
  let A := rem.filter (fun x => decide (G.adj w0 x))
  let B := rem.filter (fun x => !decide (G.adj w0 x))
  have hAB' : A.length ≤ B.length := by
    have hA_eq : A = (List.finRange n).filter (fun x => decide (x ≠ w0) && decide (G.adj w0 x)) := by
      dsimp only [A, rem]; rw [List.filter_filter]; congr 1; funext x
      by_cases hx : x ≠ w0 <;> by_cases hg : G.adj w0 x <;> simp [hx, hg]
    have hB_eq : B = (List.finRange n).filter (fun x => decide (x ≠ w0) && !decide (G.adj w0 x)) := by
      dsimp only [B, rem]; rw [List.filter_filter]; congr 1; funext x
      by_cases hx : x ≠ w0 <;> by_cases hg : G.adj w0 x <;> simp [hx, hg]
    rw [hA_eq, hB_eq]
    exact hAB
  have hndA : A.Nodup := hnd_rem.filter _
  have hndB : B.Nodup := hnd_rem.filter _
  have hAB_len : A.length + B.length = rem.length := filter_add_not_filter _ rem
  have hAB_disj : ∀ x ∈ A, x ∉ B := by
    intro x hxA hxB
    simp only [A, B, List.mem_filter, Bool.not_eq_true'] at hxA hxB
    rw [hxA.2] at hxB
    simp at hxB
  have hA_adj : ∀ x ∈ A, G.adj w0 x := by
    intro x hx
    simp only [A, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  have hB_adj : ∀ x ∈ B, G.compl.adj w0 x := by
    intro x hx
    simp only [B, rem, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact ⟨hx.1.2.symm, hx.2⟩
  have hw0_A : w0 ∉ A := fun hm => hw0_not_rem (List.mem_filter.mp hm).1
  have hw0_B : w0 ∉ B := fun hm => hw0_not_rem (List.mem_filter.mp hm).1
  let B1 := B.take A.length
  let Z := B.drop A.length
  have hB_split : B1 ++ Z = B := List.take_append_drop A.length B
  have hnd_split := nodup_split_append (hB_split ▸ hndB)
  have hndB1 : B1.Nodup := hnd_split.1
  have hndZ : Z.Nodup := hnd_split.2.1
  have hB1Z_disj : ∀ x ∈ B1, x ∉ Z := hnd_split.2.2
  have hB1_sub : ∀ x ∈ B1, x ∈ B := fun x hx => hB_split ▸ List.mem_append.mpr (Or.inl hx)
  have hZ_sub : ∀ x ∈ Z, x ∈ B := fun x hx => hB_split ▸ List.mem_append.mpr (Or.inr hx)
  have hB1_len : B1.length = A.length := by
    rw [List.length_take]
    exact Nat.min_eq_left hAB'
  have hZ_len : A.length + Z.length = B.length := by
    have := congrArg List.length hB_split
    rw [List.length_append, hB1_len] at this
    exact this
  have hAB1_disj : ∀ x ∈ A, x ∉ B1 := fun x hxA hxB1 => hAB_disj x hxA (hB1_sub x hxB1)
  have hAZ_disj : ∀ x ∈ A, x ∉ Z := fun x hxA hxZ => hAB_disj x hxA (hZ_sub x hxZ)
  let pairs := pairLists G A B1
  let PG := pairs.1
  let PGc := pairs.2
  have hpair := pairLists_spec G A B1 hB1_len.symm hndA hndB1 hAB1_disj
  rcases hpair with ⟨hPG_M, hPGc_M, hpair_sum, hPG_end, hPGc_end, hPG_v, hPGc_v, hPG_disj⟩
  change PG.length + PGc.length = A.length at hpair_sum
  let gre := greedyMaximalMatching G.compl Z
  let MZ := gre.1
  let I := gre.2
  have hgre := greedyMaximalMatching_spec G.compl Z hndZ
  rcases hgre with ⟨hMZ_M, hndI, hMZ_Z, hI_Z, hMZI_disj, hgre_len, hI_indep⟩
  change 2 * MZ.length + I.length = Z.length at hgre_len
  have hI_clique : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.adj u v := by
    intro u hu v hv huv
    have hnot := hI_indep u hu v hv huv
    simp only [SimpleGraph.compl] at hnot
    exact Classical.byContradiction fun hnadj => hnot ⟨huv, hnadj⟩
  have hw0_PG : w0 ∉ edgeVerts PG := fun hm => by
    rcases hPG_v w0 hm with h | h
    · exact hw0_A h
    · exact hw0_B (hB1_sub w0 h)
  have hw0_PGc : w0 ∉ edgeVerts PGc := fun hm => by
    rcases hPGc_v w0 hm with h | h
    · exact hw0_A h
    · exact hw0_B (hB1_sub w0 h)
  have hw0_MZ : w0 ∉ edgeVerts MZ := fun hm => hw0_B (hZ_sub w0 (hMZ_Z w0 hm))
  have hw0_I : w0 ∉ I := fun hm => hw0_B (hZ_sub w0 (hI_Z w0 hm))
  have hPG_Z_disj : ∀ v ∈ edgeVerts PG, v ∉ Z := fun v hv hvZ => by
    rcases hPG_v v hv with h | h
    · exact hAZ_disj v h hvZ
    · exact hB1Z_disj v h hvZ
  have hPGc_Z_disj : ∀ v ∈ edgeVerts PGc, v ∉ Z := fun v hv hvZ => by
    rcases hPGc_v v hv with h | h
    · exact hAZ_disj v h hvZ
    · exact hB1Z_disj v h hvZ
  let QGc := PGc ++ MZ
  have hQGc_M : IsMatching G.compl QGc :=
    hPGc_M.append hMZ_M (fun v hv hv2 => hPGc_Z_disj v hv (hMZ_Z v hv2))
  have hQGc_eir : IsEIRMatching G.compl QGc := by
    refine ⟨hQGc_M, fun e he => ?_⟩
    refine ⟨w0, ?_, ?_⟩
    · rw [edgeVerts_append, List.mem_append]
      intro hmem
      rcases hmem with h1 | h2
      · exact hw0_PGc h1
      · exact hw0_MZ h2
    · rcases List.mem_append.mp he with he1 | he2
      · right; exact hB_adj e.2 (hB1_sub e.2 (hPGc_end e he1).2)
      · left
        have he1_MZ : e.1 ∈ edgeVerts MZ := mem_edgeVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩
        exact hB_adj e.1 (hZ_sub e.1 (hMZ_Z e.1 he1_MZ))
  have hQGc_le : PGc.length + MZ.length ≤ betaEIR G.compl := by
    have h := le_betaEIR_of_exists hQGc_eir
    simp only [QGc, List.length_append] at h
    exact h
  have htotal : 2 * A.length + 2 * MZ.length + I.length = n - 1 := by omega
  by_cases hI_even : I.length = 0 ∨ I.length % 2 = 1
  · let NI := makeCliqueMatch I
    have hNI := makeCliqueMatch_mem hndI hI_clique
    let QG := PG ++ NI
    have hQG_M : IsMatching G QG :=
      hPG_M.append hNI.1 (fun v hv hv2 => hPG_Z_disj v hv (hI_Z v (hNI.2 v hv2)))
    have hQG_eir : IsEIRMatching G QG := by
      refine ⟨hQG_M, fun e he => ?_⟩
      rcases List.mem_append.mp he with he1 | he2
      · refine ⟨w0, ?_, Or.inl (hA_adj e.1 (hPG_end e he1).1)⟩
        rw [edgeVerts_append, List.mem_append]
        intro hm; rcases hm with h | h
        · exact hw0_PG h
        · exact hw0_I (hNI.2 w0 h)
      · cases hI_even with
        | inl h0 =>
          have hNI_nil : NI = [] := by
            dsimp only [NI]
            rw [List.length_eq_zero_iff.mp h0]
            rfl
          rw [hNI_nil] at he2
          simp at he2
        | inr hodd =>
          rcases makeCliqueMatch_odd_unused hndI hodd with ⟨z, hzI, hz_out⟩
          refine ⟨z, ?_, Or.inl ?_⟩
          · rw [edgeVerts_append, List.mem_append]
            intro hm; rcases hm with h | h
            · exact hPG_Z_disj z h (hI_Z z hzI)
            · exact hz_out h
          · have he1_I : e.1 ∈ I := hNI.2 e.1 (mem_edgeVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩)
            have hne_ze1 : z ≠ e.1 := fun h => hz_out (h ▸ mem_edgeVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩)
            exact hI_clique z hzI e.1 he1_I hne_ze1
    have hQG_le : PG.length + I.length / 2 ≤ betaEIR G := by
      have h := le_betaEIR_of_exists hQG_eir
      simp only [QG, List.length_append, NI, makeCliqueMatch_length] at h
      exact h
    omega
  · have hI_ge2 : 2 ≤ I.length ∧ I.length % 2 = 0 := by omega
    let Qverts := edgeVerts QGc
    by_cases hex : ∃ u₂ ∈ I, ∀ v ∈ Qverts, ¬ G.adj u₂ v
    · rcases hex with ⟨u₂, hu₂_I, hu₂_no⟩
      have hI_er1 : (I.erase u₂).length + 1 = I.length := erase_length_of_mem hu₂_I
      have hu₁_ex : ∃ u₁ ∈ I.erase u₂, True := by
        cases hL : I.erase u₂ with
        | nil => rw [hL] at hI_er1; simp at hI_er1; omega
        | cons x _ => exact ⟨x, List.mem_cons_self .., trivial⟩
      rcases hu₁_ex with ⟨u₁, hu₁_er, _⟩
      have hu₁_I : u₁ ∈ I := List.mem_of_mem_erase hu₁_er
      have hu₁₂ : u₁ ≠ u₂ := fun h => not_mem_erase_self_of_nodup hndI (h ▸ hu₁_er)
      let QGc' := (w0, u₁) :: QGc
      have hQGc'_M : IsMatching G.compl QGc' := by
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hB_adj u₁ (hZ_sub u₁ (hI_Z u₁ hu₁_I))
          · exact hQGc_M.1 e he'
        · simp only [QGc', edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, not_or]
          have hw0_Q : w0 ∉ edgeVerts QGc := by
            rw [edgeVerts_append, List.mem_append]
            intro hm; rcases hm with h | h
            · exact hw0_PGc h
            · exact hw0_MZ h
          have hu₁_Q : u₁ ∉ edgeVerts QGc := by
            rw [edgeVerts_append, List.mem_append]
            intro hm; rcases hm with h | h
            · exact hPGc_Z_disj u₁ h (hI_Z u₁ hu₁_I)
            · exact hMZI_disj u₁ h hu₁_I
          exact ⟨⟨fun h => hw0_I (h ▸ hu₁_I), hw0_Q⟩, hu₁_Q, hQGc_M.2⟩
      have hQGc'_eir : IsEIRMatching G.compl QGc' := by
        refine ⟨hQGc'_M, fun e he => ?_⟩
        refine ⟨u₂, ?_, ?_⟩
        · simp only [QGc', edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append,
            List.mem_cons, not_or]
          have hu₂_Q : u₂ ∉ Qverts := by
            change u₂ ∉ edgeVerts (PGc ++ MZ)
            rw [edgeVerts_append, List.mem_append]
            intro hm; rcases hm with h | h
            · exact hPGc_Z_disj u₂ h (hI_Z u₂ hu₂_I)
            · exact hMZI_disj u₂ h hu₂_I
          exact ⟨fun h => hw0_I (h ▸ hu₂_I), hu₁₂.symm, hu₂_Q⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · left; exact G.compl.symm (hB_adj u₂ (hZ_sub u₂ (hI_Z u₂ hu₂_I)))
          · left
            have he1_Q : e.1 ∈ Qverts := mem_edgeVerts_iff.mpr ⟨e, he', Or.inl rfl⟩
            have hne : u₂ ≠ e.1 := fun h => by
              have hu₂_Q : u₂ ∉ Qverts := by
                change u₂ ∉ edgeVerts (PGc ++ MZ)
                rw [edgeVerts_append, List.mem_append]
                intro hm; rcases hm with hm1 | hm2
                · exact hPGc_Z_disj u₂ hm1 (hI_Z u₂ hu₂_I)
                · exact hMZI_disj u₂ hm2 hu₂_I
              exact hu₂_Q (h ▸ he1_Q)
            exact ⟨hne, hu₂_no e.1 he1_Q⟩
      have hQGc'_le : PGc.length + MZ.length + 1 ≤ betaEIR G.compl := by
        have h := le_betaEIR_of_exists hQGc'_eir
        simp only [QGc', List.length_cons, QGc, List.length_append] at h
        exact h
      let I_rem := (I.erase u₂).erase u₁
      have hnd_er1 : (I.erase u₂).Nodup := erase_nodup_of_nodup hndI
      have hnd_rem : I_rem.Nodup := erase_nodup_of_nodup hnd_er1
      have hI_rem_sub : ∀ x ∈ I_rem, x ∈ I := fun x hx =>
        List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      have hI_rem_len : I_rem.length + 2 = I.length := by
        have h2 : I_rem.length + 1 = (I.erase u₂).length := erase_length_of_mem hu₁_er
        omega
      let NI' := makeCliqueMatch I_rem
      have hNI' := makeCliqueMatch_mem hnd_rem (fun u hu v hv huv =>
        hI_clique u (hI_rem_sub u hu) v (hI_rem_sub v hv) huv)
      let QG' := PG ++ NI'
      have hQG'_M : IsMatching G QG' :=
        hPG_M.append hNI'.1 (fun v hv hv2 => hPG_Z_disj v hv (hI_Z v (hI_rem_sub v (hNI'.2 v hv2))))
      have hu₂_out_NI' : u₂ ∉ edgeVerts NI' := fun hm =>
        not_mem_erase_self_of_nodup hndI (List.mem_of_mem_erase (hNI'.2 u₂ hm))
      have hQG'_eir : IsEIRMatching G QG' := by
        refine ⟨hQG'_M, fun e he => ?_⟩
        rcases List.mem_append.mp he with he1 | he2
        · refine ⟨w0, ?_, Or.inl (hA_adj e.1 (hPG_end e he1).1)⟩
          rw [edgeVerts_append, List.mem_append]
          intro hm; rcases hm with h | h
          · exact hw0_PG h
          · exact hw0_I (hI_rem_sub w0 (hNI'.2 w0 h))
        · refine ⟨u₂, ?_, Or.inl ?_⟩
          · rw [edgeVerts_append, List.mem_append]
            intro hm; rcases hm with h | h
            · exact hPG_Z_disj u₂ h (hI_Z u₂ hu₂_I)
            · exact hu₂_out_NI' h
          · have he1_I : e.1 ∈ I := hI_rem_sub e.1 (hNI'.2 e.1 (mem_edgeVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩))
            have hne : u₂ ≠ e.1 := fun h => hu₂_out_NI' (h ▸ mem_edgeVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩)
            exact hI_clique u₂ hu₂_I e.1 he1_I hne
      have hQG'_le : PG.length + I_rem.length / 2 ≤ betaEIR G := by
        have h := le_betaEIR_of_exists hQG'_eir
        simp only [QG', List.length_append, NI', makeCliqueMatch_length] at h
        exact h
      omega
    · have hall : ∀ u ∈ I, ∃ v ∈ Qverts, G.adj u v := fun u hu =>
        Classical.byContradiction fun hnone => hex ⟨u, hu, fun v hv hadj => hnone ⟨v, hv, hadj⟩⟩
      let NI := makeCliqueMatch I
      have hNI := makeCliqueMatch_mem hndI hI_clique
      let QG := PG ++ NI
      have hQG_M : IsMatching G QG :=
        hPG_M.append hNI.1 (fun v hv hv2 => hPG_Z_disj v hv (hI_Z v (hNI.2 v hv2)))
      have hQ_disj_QG : ∀ v ∈ Qverts, v ∉ edgeVerts QG := by
        intro v hvQ hvQG
        change v ∈ edgeVerts (PGc ++ MZ) at hvQ
        rw [edgeVerts_append, List.mem_append] at hvQ
        rw [edgeVerts_append, List.mem_append] at hvQG
        rcases hvQ with h1 | h2 <;> rcases hvQG with h3 | h4
        · exact hPG_disj v h3 h1
        · exact hPGc_Z_disj v h1 (hI_Z v (hNI.2 v h4))
        · exact hPG_Z_disj v h3 (hMZ_Z v h2)
        · exact hMZI_disj v h2 (hNI.2 v h4)
      have hQG_eir : IsEIRMatching G QG := by
        refine ⟨hQG_M, fun e he => ?_⟩
        rcases List.mem_append.mp he with he1 | he2
        · refine ⟨w0, ?_, Or.inl (hA_adj e.1 (hPG_end e he1).1)⟩
          rw [edgeVerts_append, List.mem_append]
          intro hm; rcases hm with h | h
          · exact hw0_PG h
          · exact hw0_I (hNI.2 w0 h)
        · have he1_I : e.1 ∈ I := hNI.2 e.1 (mem_edgeVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩)
          rcases hall e.1 he1_I with ⟨v, hvQ, hadj⟩
          exact ⟨v, hQ_disj_QG v hvQ, Or.inl (G.symm hadj)⟩
      have hQG_le : PG.length + I.length / 2 ≤ betaEIR G := by
        have h := le_betaEIR_of_exists hQG_eir
        simp only [QG, List.length_append, NI, makeCliqueMatch_length] at h
        exact h
      omega

theorem eIR_ng_sum_lower {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) :
    (n - 1) / 2 ≤ betaEIR G + betaEIR G.compl := by
  let w0 : Fin n := ⟨0, hn⟩
  let A_cnt := ((List.finRange n).filter (fun x => decide (x ≠ w0) && decide (G.adj w0 x))).length
  let B_cnt := ((List.finRange n).filter (fun x => decide (x ≠ w0) && !decide (G.adj w0 x))).length
  by_cases hAB : A_cnt ≤ B_cnt
  · exact eIR_ng_sum_lower_wlog hn G hAB
  · have hswap := eIR_ng_sum_lower_wlog hn G.compl (by
      have hA_eq :
          (List.finRange n).filter (fun x => decide (x ≠ w0) && decide (G.compl.adj w0 x)) =
          (List.finRange n).filter (fun x => decide (x ≠ w0) && !decide (G.adj w0 x)) := by
        congr 1; funext x
        by_cases hx : x ≠ w0
        · have hx' : w0 ≠ x := hx.symm
          simp [hx, hx', SimpleGraph.compl]
        · simp [hx]
      have hB_eq :
          (List.finRange n).filter (fun x => decide (x ≠ w0) && !decide (G.compl.adj w0 x)) =
          (List.finRange n).filter (fun x => decide (x ≠ w0) && decide (G.adj w0 x)) := by
        congr 1; funext x
        by_cases hx : x ≠ w0
        · have hx' : w0 ≠ x := hx.symm
          simp [hx, hx', SimpleGraph.compl]
        · simp [hx]
      rw [hA_eq, hB_eq]
      omega)
    rw [betaEIR_compl_compl] at hswap
    omega

theorem eIR_three_exact (G : SimpleGraph 3) :
    betaEIR G + betaEIR G.compl = 1 ∧ betaEIR G * betaEIR G.compl = 0 := by
  have hlo := eIR_ng_sum_lower (n := 3) (by omega) G
  have hb1 : betaEIR G ≤ 1 := by
    have := betaEIR_le_half_pred (n := 3) (by omega) G
    omega
  have hb2 : betaEIR G.compl ≤ 1 := by
    have := betaEIR_le_half_pred (n := 3) (by omega) G.compl
    omega
  have hno_both : ¬ (1 ≤ betaEIR G ∧ 1 ≤ betaEIR G.compl) := by
    intro ⟨h1, h2⟩
    rcases exists_of_betaEIR G with ⟨M1, hM1, hlen1⟩
    rcases exists_of_betaEIR G.compl with ⟨M2, hM2, hlen2⟩
    have hm1_pos : 1 ≤ M1.length := by omega
    have hm2_pos : 1 ≤ M2.length := by omega
    let e1 := M1.get ⟨0, hm1_pos⟩
    let e2 := M2.get ⟨0, hm2_pos⟩
    have he1_mem := List.get_mem M1 ⟨0, hm1_pos⟩
    have he2_mem := List.get_mem M2 ⟨0, hm2_pos⟩
    rcases hM1.2 e1 he1_mem with ⟨w1, hw1, hadj1⟩
    rcases hM2.2 e2 he2_mem with ⟨w2, hw2, hadj2⟩
    let canon (u v : Fin 3) : Fin 3 × Fin 3 :=
      if u.val ≤ v.val then (u, v) else (v, u)
    let pairs3 : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 2)]
    have canon_ne_mem : ∀ u v : Fin 3, u ≠ v → canon u v ∈ pairs3 := by
      intro u v hne
      have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
      have hu := u.isLt; have hv := v.isLt
      simp only [canon, pairs3]
      split <;> (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff]; omega)
    let ep1a := canon e1.1 e1.2
    let ep1b := if G.adj w1 e1.1 then canon w1 e1.1 else canon w1 e1.2
    let ep2a := canon e2.1 e2.2
    let ep2b := if G.compl.adj w2 e2.1 then canon w2 e2.1 else canon w2 e2.2
    have hw1_1 : w1 ≠ e1.1 := fun h => hw1 (h ▸ mem_edgeVerts_iff.mpr ⟨e1, he1_mem, Or.inl rfl⟩)
    have hw1_2 : w1 ≠ e1.2 := fun h => hw1 (h ▸ mem_edgeVerts_iff.mpr ⟨e1, he1_mem, Or.inr rfl⟩)
    have hw2_1 : w2 ≠ e2.1 := fun h => hw2 (h ▸ mem_edgeVerts_iff.mpr ⟨e2, he2_mem, Or.inl rfl⟩)
    have hw2_2 : w2 ≠ e2.2 := fun h => hw2 (h ▸ mem_edgeVerts_iff.mpr ⟨e2, he2_mem, Or.inr rfl⟩)
    have he1_ne : e1.1 ≠ e1.2 := hM1.1.edge_ne he1_mem
    have he2_ne : e2.1 ≠ e2.2 := hM2.1.edge_ne he2_mem
    have hG_p : G.adj ep1a.1 ep1a.2 ∧ G.adj ep1b.1 ep1b.2 := by
      constructor
      · have h := hM1.1.1 e1 he1_mem
        simp only [ep1a, canon]; split; exact h; exact G.symm h
      · simp only [ep1b]; split
        · next h => simp only [canon]; split; exact h; exact G.symm h
        · next hnot =>
          have h : G.adj w1 e1.2 := hadj1.elim (fun h => absurd h hnot) id
          simp only [canon]; split; exact h; exact G.symm h
    have hGc_p : G.compl.adj ep2a.1 ep2a.2 ∧ G.compl.adj ep2b.1 ep2b.2 := by
      constructor
      · have h := hM2.1.1 e2 he2_mem
        simp only [ep2a, canon]; split; exact h; exact G.compl.symm h
      · simp only [ep2b]; split
        · next h => simp only [canon]; split; exact h; exact G.compl.symm h
        · next hnot =>
          have h : G.compl.adj w2 e2.2 := hadj2.elim (fun h => absurd h hnot) id
          simp only [canon]; split; exact h; exact G.compl.symm h
    have hep1_ne : ep1a ≠ ep1b := by
      intro heq
      have hmem : ep1a = ep1b := heq
      simp only [ep1a, ep1b, canon] at hmem
      split at hmem <;> split at hmem <;> split at hmem <;>
        simp [Fin.ext_iff] at hmem <;> omega
    have hep2_ne : ep2a ≠ ep2b := by
      intro heq
      have hmem : ep2a = ep2b := heq
      simp only [ep2a, ep2b, canon] at hmem
      split at hmem <;> split at hmem <;> split at hmem <;>
        simp [Fin.ext_iff] at hmem <;> omega
    have hL4_nd : ([ep1a, ep1b, ep2a, ep2b]).Nodup := by
      have hdisj_G_Gc : ∀ p q : Fin 3 × Fin 3, G.adj p.1 p.2 → G.compl.adj q.1 q.2 → p ≠ q := by
        intro p q hp hq heq
        subst heq
        exact hq.2 hp
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hep1_ne, hdisj_G_Gc _ _ hG_p.1 hGc_p.1, hdisj_G_Gc _ _ hG_p.1 hGc_p.2⟩,
        ⟨hdisj_G_Gc _ _ hG_p.2 hGc_p.1, hdisj_G_Gc _ _ hG_p.2 hGc_p.2⟩, hep2_ne⟩
    have hL4_sub : ∀ p ∈ [ep1a, ep1b, ep2a, ep2b], p ∈ pairs3 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact canon_ne_mem _ _ he1_ne
      · dsimp only [ep1b]; split
        · exact canon_ne_mem _ _ hw1_1
        · exact canon_ne_mem _ _ hw1_2
      · exact canon_ne_mem _ _ he2_ne
      · dsimp only [ep2b]; split
        · exact canon_ne_mem _ _ hw2_1
        · exact canon_ne_mem _ _ hw2_2
    have hle4 := nodup_length_le_of_subset hL4_nd hL4_sub
    simp [pairs3] at hle4
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos (betaEIR G) with h0 | hpos
  · simp [h0]
  · have h0' : betaEIR G.compl = 0 := by omega
    simp [h0']

/-- Witness family `E_n` for `n ≥ 4`, achieving `betaEIR(E_n) = betaEIR(E_n^c) = ⌊(n-1)/2⌋`. -/
def witnessEIR (n : Nat) : SimpleGraph n :=
  if n = 4 then pathGraph n
  else
    let k := (n - 1) / 2
    { adj := fun u v =>
        (u.val < 2 * k ∧ v.val < 2 * k ∧ u.val ≠ v.val ∧ u.val / 2 = v.val / 2) ∨
        (u.val = 2 * k ∧ v.val < 2 * k ∧ v.val % 2 = 0) ∨
        (v.val = 2 * k ∧ u.val < 2 * k ∧ u.val % 2 = 0)
      loopless := by intro u h; rcases h with h | h | h <;> omega
      symm := by
        intro u v h
        rcases h with ⟨h1, h2, h3, h4⟩ | h | h
        · exact Or.inl ⟨h2, h1, h3.symm, h4.symm⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      decAdj := fun _ _ => inferInstance }

theorem witnessEIR_exact {n : Nat} (hn : 4 ≤ n) :
    betaEIR (witnessEIR n) = (n - 1) / 2 ∧
    betaEIR (witnessEIR n).compl = (n - 1) / 2 := by
  by_cases hn4 : n = 4
  · subst hn4
    have hM1 : IsEIRMatching (witnessEIR 4) [(0, 1)] := by
      refine ⟨⟨fun e he => ?_, by decide⟩, fun e he => ?_⟩
      · simp at he; subst he; change (pathGraph 4).adj 0 1; decide
      · simp at he; subst he
        refine ⟨2, by decide, Or.inr (by change (pathGraph 4).adj 2 1; decide)⟩
    have hM2 : IsEIRMatching (witnessEIR 4).compl [(0, 2)] := by
      refine ⟨⟨fun e he => ?_, by decide⟩, fun e he => ?_⟩
      · simp at he; subst he
        change (0 : Fin 4) ≠ 2 ∧ ¬ (pathGraph 4).adj 0 2
        decide
      · simp at he; subst he
        refine ⟨3, by decide, Or.inl (by change (3 : Fin 4) ≠ 0 ∧ ¬ (pathGraph 4).adj 3 0; decide)⟩
    have h1 := le_betaEIR_of_exists hM1
    have h2 := le_betaEIR_of_exists hM2
    have hu1 := betaEIR_le_half_pred (by omega) (witnessEIR 4)
    have hu2 := betaEIR_le_half_pred (by omega) (witnessEIR 4).compl
    simp at h1 h2
    omega
  · have hn5 : 5 ≤ n := by omega
    let k := (n - 1) / 2
    have hk2 : 2 ≤ k := by omega
    let M1 : List (Fin n × Fin n) :=
      (List.finRange k).map (fun i => (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))
    have hM1 : IsMatching (witnessEIR n) M1 := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        have hi := i.isLt
        simp only [witnessEIR, hn4, ite_false]
        left
        refine ⟨by omega, by omega, by simp, by omega⟩
      · apply edgeVerts_map_nodup (List.nodup_finRange k)
        · intro i _; simp [Fin.ext_iff]
        · intro i _ j _ hij
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    let wstar : Fin n := ⟨2 * k, by omega⟩
    have hEIR1 : IsEIRMatching (witnessEIR n) M1 := by
      refine ⟨hM1, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      have hi := i.isLt
      refine ⟨wstar, ?_, Or.inl ?_⟩
      · intro hw
        rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
          rcases List.mem_map.mp he' with ⟨j, _, rfl⟩ <;>
          simp [wstar, Fin.ext_iff] at h <;> omega
      · simp only [witnessEIR, hn4, ite_false]
        right; left
        refine ⟨rfl, by simp; omega, by simp⟩
    let M2 : List (Fin n × Fin n) :=
      (List.finRange k).map (fun i =>
        (⟨2 * i.val, by omega⟩, ⟨2 * ((i.val + 1) % k) + 1, by
          have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega⟩))
    have hM2 : IsMatching (witnessEIR n).compl M2 := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        have hi := i.isLt
        have hm := Nat.mod_lt (i.val + 1) (by omega : 0 < k)
        have hmod_ne : (i.val + 1) % k ≠ i.val := by
          by_cases hlt : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have heq : i.val + 1 = k := by omega
            rw [heq, Nat.mod_self]; omega
        simp only [SimpleGraph.compl, witnessEIR, hn4, ite_false]
        refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
        intro hadj
        rcases hadj with ⟨_, _, _, hdiv⟩ | h | h
        · omega
        · omega
        · omega
      · apply edgeVerts_map_nodup (List.nodup_finRange k)
        · intro i _; simp [Fin.ext_iff]; omega
        · intro i _ j _ hij
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hi := i.isLt; have hj := j.isLt
          have hmod_ne : (i.val + 1) % k ≠ (j.val + 1) % k := by
            intro hcon
            by_cases h1 : i.val + 1 < k <;> by_cases h2 : j.val + 1 < k
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcon; omega
            · have : j.val + 1 = k := by omega
              rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hcon; omega
            · have : i.val + 1 = k := by omega
              rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hcon; omega
            · omega
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff]
          · omega
          · omega
          · omega
          · intro hcon; apply hmod_ne; omega
    have hEIR2 : IsEIRMatching (witnessEIR n).compl M2 := by
      refine ⟨hM2, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      have hm := Nat.mod_lt (i.val + 1) (by omega : 0 < k)
      refine ⟨wstar, ?_, Or.inr ?_⟩
      · intro hw
        rcases mem_edgeVerts_iff.mp hw with ⟨e', he', h | h⟩ <;>
          rcases List.mem_map.mp he' with ⟨j, _, rfl⟩ <;>
          simp [wstar, Fin.ext_iff] at h
        · have := j.isLt; omega
        · have := Nat.mod_lt (j.val + 1) (by omega : 0 < k); omega
      · simp only [SimpleGraph.compl, witnessEIR, hn4, ite_false]
        refine ⟨by simp [wstar, Fin.ext_iff]; omega, ?_⟩
        intro hadj
        dsimp only [wstar] at hadj
        rcases hadj with h | h | h <;> omega
    have h1 := le_betaEIR_of_exists hEIR1
    have h2 := le_betaEIR_of_exists hEIR2
    have hlen1 : M1.length = k := by simp [M1]
    have hlen2 : M2.length = k := by simp [M2]
    rw [hlen1] at h1
    rw [hlen2] at h2
    have hu1 := betaEIR_le_half_pred (by omega) (witnessEIR n)
    have hu2 := betaEIR_le_half_pred (by omega) (witnessEIR n).compl
    omega

/-- Complete OP-4 Nordhaus-Gaddum theorem for `eIR` across all `n`. -/
theorem eIR_nordhaus_gaddum_exact :
    (∀ {n : Nat}, n ≤ 2 → ∀ G : SimpleGraph n, betaEIR G + betaEIR G.compl = 0 ∧ betaEIR G * betaEIR G.compl = 0) ∧
    (∀ G : SimpleGraph 3, betaEIR G + betaEIR G.compl = 1 ∧ betaEIR G * betaEIR G.compl = 0) ∧
    (∀ {n : Nat}, 4 ≤ n → ∀ G : SimpleGraph n,
      (n - 1) / 2 ≤ betaEIR G + betaEIR G.compl ∧
      betaEIR G + betaEIR G.compl ≤ 2 * ((n - 1) / 2) ∧
      betaEIR G * betaEIR G.compl ≤ ((n - 1) / 2) * ((n - 1) / 2)) ∧
    (∀ {n : Nat}, 4 ≤ n →
      betaEIR (witnessEIR n) + betaEIR (witnessEIR n).compl = 2 * ((n - 1) / 2) ∧
      betaEIR (witnessEIR n) * betaEIR (witnessEIR n).compl = ((n - 1) / 2) * ((n - 1) / 2) ∧
      betaEIR (completeGraph n) + betaEIR (completeGraph n).compl = (n - 1) / 2 ∧
      betaEIR (completeGraph n) * betaEIR (completeGraph n).compl = 0) := by
  refine ⟨?_, eIR_three_exact, ?_, ?_⟩
  · intro n hn G
    have h1 := eIR_n_le_two hn G
    have h2 := eIR_n_le_two hn G.compl
    simp [h1, h2]
  · intro n hn G
    have hlo := eIR_ng_sum_lower (by omega) G
    have hu1 := betaEIR_le_half_pred (by omega) G
    have hu2 := betaEIR_le_half_pred (by omega) G.compl
    have hb1 : betaEIR G ≤ (n - 1) / 2 := by omega
    have hb2 : betaEIR G.compl ≤ (n - 1) / 2 := by omega
    exact ⟨hlo, by omega, Nat.mul_le_mul hb1 hb2⟩
  · intro n hn
    rcases witnessEIR_exact hn with ⟨hw1, hw2⟩
    have hc1 := (beta_completeGraph_exact (n := n)).1 (by omega)
    have hc2 : betaEIR (completeGraph n).compl = 0 := by
      apply Nat.le_zero.mp
      apply betaEIR_le_of_forall
      intro L hL
      cases L with
      | nil => simp
      | cons e _ =>
        have hadj := hL.1.1 e (List.mem_cons_self ..)
        exact False.elim (hadj.2 (hL.1.edge_ne (List.mem_cons_self ..)))
    rw [hw1, hw2, hc1, hc2]
    exact ⟨by omega, rfl, by omega, by simp⟩

/-! ## 6. OP-4: Exact Feasible Region and Bounds for `vIR` -/

/-! ### 6.1 Bipartite Edge-Counting Cap and 4-Set Venn Inequality -/

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.succ_mul]
    omega

private theorem sum_map_le {α : Type} {f g : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have has := sum_map_le as (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem filter_length_le_one_of_unique {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) →
      (l.filter p).length ≤ 1
  | [], _, _ => by simp
  | a :: as, hnd, huniq => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact filter_length_le_one_of_unique p hnd.2
        (fun x hx y hy => huniq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    · simp only [↓reduceIte, List.length_cons]
      have hnil : as.filter p = [] := by
        cases hf : as.filter p with
        | nil => rfl
        | cons z _ =>
          exfalso
          have hmem : z ∈ as.filter p := hf ▸ List.mem_cons_self ..
          rw [List.mem_filter] at hmem
          have heq := huniq a (List.mem_cons_self ..) z (List.mem_cons_of_mem a hmem.1) hp hmem.2
          exact hnd.1 (heq ▸ hmem.1)
      rw [hnil]
      simp

private theorem sum_map_filter_swap {α : Type} (p : α → α → Bool)
    (hsymm : ∀ x y, p x y = p y x) :
    ∀ (U V : List α),
      (U.map (fun u => (V.filter (fun v => p u v)).length)).sum =
      (V.map (fun v => (U.filter (fun u => p v u)).length)).sum
  | [], V => by
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    symm
    have h0 : V.map (fun _ => 0) = V.map (fun _ => 0) := rfl
    have hc := sum_map_const V 0
    simpa using hc
  | u :: us, V => by
    simp only [List.map_cons, List.sum_cons]
    have ih := sum_map_filter_swap p hsymm us V
    rw [ih]
    have hstep : (V.map (fun v => ((u :: us).filter (fun w => p v w)).length)).sum =
        (V.filter (fun v => p u v)).length +
        (V.map (fun v => (us.filter (fun w => p v w)).length)).sum := by
      have hdecomp : ∀ v, ((u :: us).filter (fun w => p v w)).length =
          (if p u v then 1 else 0) + (us.filter (fun w => p v w)).length := by
        intro v
        simp only [List.filter_cons, hsymm v u]
        cases p u v <;> simp <;> omega
      have hfun : V.map (fun v => ((u :: us).filter (fun w => p v w)).length) =
          V.map (fun v => (if p u v then 1 else 0) + (us.filter (fun w => p v w)).length) := by
        congr 1; funext v; exact hdecomp v
      rw [hfun, sum_map_add]
      congr 1
      clear hfun hdecomp ih
      induction V with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p u v <;> simp [ihv] <;> omega
    exact hstep.symm

/-- Number of ordered pairs `(u, v) ∈ U × V` adjacent in `H`. -/
private def edgeCount {n : Nat} (H : SimpleGraph n) (U V : List (Fin n)) : Nat :=
  (U.map (fun u => (V.filter (fun v => decide (H.adj u v))).length)).sum

private theorem edgeCount_swap {n : Nat} (H : SimpleGraph n) (U V : List (Fin n)) :
    edgeCount H U V = edgeCount H V U := by
  apply sum_map_filter_swap
  intro x y
  by_cases h : H.adj x y
  · have hyx : H.adj y x := H.symm h
    simp [h, hyx]
  · have hyx : ¬ H.adj y x := fun h' => h (H.symm h')
    simp [h, hyx]

private theorem edgeCount_le_left {n : Nat} (H : SimpleGraph n) {U V : List (Fin n)}
    (hdeg : ∀ u ∈ U, (V.filter (fun v => decide (H.adj u v))).length ≤ 1) :
    edgeCount H U V ≤ U.length := by
  have hle := sum_map_le U hdeg
  rw [sum_map_const, Nat.mul_one] at hle
  exact hle

private theorem edgeCount_le_right {n : Nat} (H : SimpleGraph n) {U V : List (Fin n)}
    (hdeg : ∀ v ∈ V, (U.filter (fun u => decide (H.adj v u))).length ≤ 1) :
    edgeCount H U V ≤ V.length := by
  rw [edgeCount_swap]
  exact edgeCount_le_left H hdeg

private theorem edgeCount_add_compl {n : Nat} (G : SimpleGraph n) {U V : List (Fin n)}
    (hdisj : ∀ u ∈ U, u ∉ V) :
    edgeCount G U V + edgeCount G.compl U V = U.length * V.length := by
  unfold edgeCount
  rw [← sum_map_add]
  have hterm : ∀ u ∈ U,
      (V.filter (fun v => decide (G.adj u v))).length +
      (V.filter (fun v => decide (G.compl.adj u v))).length = V.length := by
    intro u hu
    have hnot : ∀ (L : List (Fin n)), u ∉ L →
        L.filter (fun v => decide (G.compl.adj u v)) =
        L.filter (fun v => !decide (G.adj u v)) := by
      intro L hnotL
      induction L with
      | nil => simp
      | cons v vs ih =>
        have huv : u ≠ v := fun h => hnotL (h ▸ List.mem_cons_self ..)
        have hdisj' : u ∉ vs := fun h => hnotL (List.mem_cons_of_mem v h)
        simp only [List.filter_cons]
        by_cases hadj : G.adj u v
        · have hnotc : ¬ G.compl.adj u v := fun h => h.2 hadj
          simp [hadj, hnotc]
          exact ih hdisj'
        · have hc : G.compl.adj u v := ⟨huv, hadj⟩
          simp [hadj, hc]
          exact ih hdisj'
    rw [hnot V (hdisj u hu)]
    exact filter_add_not_filter _ V
  have hsum : (U.map (fun u =>
      (V.filter (fun v => decide (G.adj u v))).length +
      (V.filter (fun v => decide (G.compl.adj u v))).length)).sum =
      (U.map (fun _ => V.length)).sum := by
    have hrec : ∀ (L : List (Fin n)),
        (∀ u ∈ L, (V.filter (fun v => decide (G.adj u v))).length +
          (V.filter (fun v => decide (G.compl.adj u v))).length = V.length) →
        (L.map (fun u =>
          (V.filter (fun v => decide (G.adj u v))).length +
          (V.filter (fun v => decide (G.compl.adj u v))).length)).sum =
          (L.map (fun _ => V.length)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hL a (List.mem_cons_self ..)
        have has := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
        omega
    exact hrec U hterm
  rw [hsum, sum_map_const]

/-- Bipartite Cap Lemma: if both `G` and `G^c` have max degree `≤ 1` between disjoint `U, V`,
    then `|U| ≥ 1 ∧ |V| ≥ 1 → |U| ≤ 2 ∧ |V| ≤ 2`. -/
private theorem bipartite_cap {n : Nat} (G : SimpleGraph n) {U V : List (Fin n)}
    (hdisj : ∀ u ∈ U, u ∉ V)
    (hG1 : ∀ u ∈ U, (V.filter (fun v => decide (G.adj u v))).length ≤ 1)
    (hG2 : ∀ v ∈ V, (U.filter (fun u => decide (G.adj v u))).length ≤ 1)
    (hGc1 : ∀ u ∈ U, (V.filter (fun v => decide (G.compl.adj u v))).length ≤ 1)
    (hGc2 : ∀ v ∈ V, (U.filter (fun u => decide (G.compl.adj v u))).length ≤ 1)
    (hu : 1 ≤ U.length) (hv : 1 ≤ V.length) :
    U.length ≤ 2 ∧ V.length ≤ 2 := by
  have h1 := edgeCount_le_left G hG1
  have h2 := edgeCount_le_right G hG2
  have h3 := edgeCount_le_left G.compl hGc1
  have h4 := edgeCount_le_right G.compl hGc2
  have hsum := edgeCount_add_compl G hdisj
  have hUV1 : U.length * V.length ≤ 2 * U.length := by omega
  have hUV2 : U.length * V.length ≤ 2 * V.length := by omega
  constructor
  · by_cases hle : U.length ≤ 2
    · exact hle
    · have h3V : 3 * V.length ≤ U.length * V.length := Nat.mul_le_mul_right V.length (by omega)
      omega
  · by_cases hle : V.length ≤ 2
    · exact hle
    · have h3U : U.length * 3 ≤ U.length * V.length := Nat.mul_le_mul_left U.length (by omega)
      omega

/-- 4-Set Venn Inequality on `l : List α` when `vm, w` are disjoint and `vmp, wp` are disjoint. -/
private theorem venn_four_disjoint {α : Type} (vm w vmp wp : α → Bool) (l : List α)
    (h1 : ∀ x ∈ l, ¬ (vm x = true ∧ w x = true))
    (h2 : ∀ x ∈ l, ¬ (vmp x = true ∧ wp x = true)) :
    (l.filter vm).length + (l.filter w).length + (l.filter vmp).length + (l.filter wp).length ≤
      l.length +
      (l.filter (fun x => vm x && vmp x)).length +
      (l.filter (fun x => w x && vmp x)).length +
      (l.filter (fun x => vm x && wp x)).length +
      (l.filter (fun x => w x && wp x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx1 := h1 x (List.mem_cons_self ..)
    have hx2 := h2 x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h1 y (List.mem_cons_of_mem x hy))
      (fun y hy => h2 y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons, List.length_cons]
    cases hvm : vm x <;> cases hw : w x <;> cases hvmp : vmp x <;> cases hwp : wp x <;>
      simp [hvm, hw, hvmp, hwp] at hx1 hx2 ⊢ <;> omega

/-- Construct private-neighbor witness list `W` for a `vIR` matching `M` with degree `≤ 1` properties. -/
private theorem vir_priv_structure {n : Nat} {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsVIRMatching G M) :
    ∃ W : List (Fin n),
      W.Nodup ∧
      W.length = M.length ∧
      (∀ w ∈ W, w ∉ edgeVerts M) ∧
      (∀ w ∈ W, ∀ u₁ ∈ edgeVerts M, ∀ u₂ ∈ edgeVerts M, G.adj w u₁ → G.adj w u₂ → u₁ = u₂) ∧
      (∀ v ∈ edgeVerts M, ∀ w₁ ∈ W, ∀ w₂ ∈ W, G.adj w₁ v → G.adj w₂ v → w₁ = w₂) := by
  classical
  cases M with
  | nil =>
    exact ⟨[], List.nodup_nil, rfl, (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons e0 rest =>
    let M' := e0 :: rest
    have hM' : IsVIRMatching G M' := hM
    let priv (e : Fin n × Fin n) : Fin n :=
      if h : e ∈ M' then Classical.choose (hM'.2 e h) else e0.1
    have hpriv_eq : ∀ (e : Fin n × Fin n) (he : e ∈ M'),
        priv e = Classical.choose (hM'.2 e he) := by
      intro e he; dsimp only [priv]; split; rfl; contradiction
    have hpriv_out : ∀ e ∈ M', priv e ∉ edgeVerts M' := by
      intro e he; rw [hpriv_eq e he]; exact (Classical.choose_spec (hM'.2 e he)).1
    have hpriv_prop : ∀ e ∈ M',
        (G.adj (priv e) e.1 ∧ ∀ u ∈ edgeVerts M', G.adj (priv e) u → u = e.1) ∨
        (G.adj (priv e) e.2 ∧ ∀ u ∈ edgeVerts M', G.adj (priv e) u → u = e.2) := by
      intro e he; rw [hpriv_eq e he]; exact (Classical.choose_spec (hM'.2 e he)).2
    have hpriv_inj : ∀ e₁ ∈ M', ∀ e₂ ∈ M', priv e₁ = priv e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      exact Classical.byContradiction fun hne => by
        have hdisj := hM'.1.disjoint_endpoints he₁ he₂ hne
        have hp1 := hpriv_prop e₁ he₁
        have hp2 := hpriv_prop e₂ he₂
        have he₂_1 : e₂.1 ∈ edgeVerts M' := mem_edgeVerts_iff.mpr ⟨e₂, he₂, Or.inl rfl⟩
        have he₂_2 : e₂.2 ∈ edgeVerts M' := mem_edgeVerts_iff.mpr ⟨e₂, he₂, Or.inr rfl⟩
        rcases hp1 with ⟨_, huniq1⟩ | ⟨_, huniq1⟩ <;> rcases hp2 with ⟨ha2, _⟩ | ⟨ha2, _⟩
        · exact hdisj.1 (huniq1 e₂.1 he₂_1 (heq ▸ ha2)).symm
        · exact hdisj.2.1 (huniq1 e₂.2 he₂_2 (heq ▸ ha2)).symm
        · exact hdisj.2.2.1 (huniq1 e₂.1 he₂_1 (heq ▸ ha2)).symm
        · exact hdisj.2.2.2 (huniq1 e₂.2 he₂_2 (heq ▸ ha2)).symm
    let W := M'.map priv
    refine ⟨W, nodup_map_on hpriv_inj hM'.1.nodup_edges, List.length_map .., ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
      exact hpriv_out e he
    · intro w hw u₁ hu₁ u₂ hu₂ hadj1 hadj2
      rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
      rcases hpriv_prop e he with ⟨_, huniq⟩ | ⟨_, huniq⟩
      · exact (huniq u₁ hu₁ hadj1).trans (huniq u₂ hu₂ hadj2).symm
      · exact (huniq u₁ hu₁ hadj1).trans (huniq u₂ hu₂ hadj2).symm
    · intro v hv w₁ hw₁ w₂ hw₂ hadj1 hadj2
      rcases List.mem_map.mp hw₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.mp hw₂ with ⟨e₂, he₂, rfl⟩
      suffices heq : e₁ = e₂ by rw [heq]
      exact Classical.byContradiction fun hne => by
        have hdisj := hM'.1.disjoint_endpoints he₁ he₂ hne
        rcases hpriv_prop e₁ he₁ with ⟨_, hu1⟩ | ⟨_, hu1⟩ <;>
          rcases hpriv_prop e₂ he₂ with ⟨_, hu2⟩ | ⟨_, hu2⟩
        · exact hdisj.1 ((hu1 v hv hadj1).symm.trans (hu2 v hv hadj2))
        · exact hdisj.2.1 ((hu1 v hv hadj1).symm.trans (hu2 v hv hadj2))
        · exact hdisj.2.2.1 ((hu1 v hv hadj1).symm.trans (hu2 v hv hadj2))
        · exact hdisj.2.2.2 ((hu1 v hv hadj1).symm.trans (hu2 v hv hadj2))

/-- If both `G` and `G^c` have a nonempty `vIR` matching, then `n ≥ 4`. -/
theorem vir_both_pos_ge_four {n : Nat} (G : SimpleGraph n)
    (h1 : 1 ≤ betaVIR G) (h2 : 1 ≤ betaVIR G.compl) : 4 ≤ n := by
  have he1 : 1 ≤ betaEIR G := Nat.le_trans h1 (betaVIR_le_betaEIR G)
  have he2 : 1 ≤ betaEIR G.compl := Nat.le_trans h2 (betaVIR_le_betaEIR G.compl)
  match n, G, he1, he2 with
  | 0, G, he1, _ => have h0 := eIR_n_le_two (n := 0) (by omega) G; omega
  | 1, G, he1, _ => have h0 := eIR_n_le_two (n := 1) (by omega) G; omega
  | 2, G, he1, _ => have h0 := eIR_n_le_two (n := 2) (by omega) G; omega
  | 3, G, he1, he2 =>
    have hmul := (eIR_three_exact G).2
    have hpos : 1 ≤ betaEIR G * betaEIR G.compl := Nat.mul_pos he1 he2
    omega
  | _ + 4, _, _, _ => omega

/-- Necessity direction of the exact `vIR` Nordhaus-Gaddum Feasible Region Theorem. -/
theorem vIR_feasible_necessity {n : Nat} (G : SimpleGraph n) :
    let a := min (betaVIR G) (betaVIR G.compl)
    let b := max (betaVIR G) (betaVIR G.compl)
    (a = 0 → 3 * b ≤ n) ∧
    (1 ≤ a → 4 ≤ n ∧ ((3 * a + b ≤ n ∧ 3 * b ≤ n) ∨ (2 ≤ a ∧ a + 3 * b - 2 ≤ n))) := by
  intro a b
  have main_wlog : ∀ (H : SimpleGraph n), betaVIR H ≤ betaVIR H.compl →
      let a' := betaVIR H
      let b' := betaVIR H.compl
      (a' = 0 → 3 * b' ≤ n) ∧
      (1 ≤ a' → 4 ≤ n ∧ ((3 * a' + b' ≤ n ∧ 3 * b' ≤ n) ∨ (2 ≤ a' ∧ a' + 3 * b' - 2 ≤ n))) := by
    intro H hle a' b'
    refine ⟨fun _ => betaVIR_le_third H.compl, fun ha' => ?_⟩
    rcases exists_of_betaVIR H with ⟨M, hM, hlenM⟩
    rcases exists_of_betaVIR H.compl with ⟨Mp, hMp, hlenMp⟩
    rcases vir_priv_structure hM with ⟨W, hndW, hlenW, hW_out, hW_uniq_u, hW_uniq_w⟩
    rcases vir_priv_structure hMp with ⟨Wp, hndWp, hlenWp, hWp_out, hWp_uniq_u, hWp_uniq_w⟩
    let all := List.finRange n
    let vm (x : Fin n) : Bool := decide (x ∈ edgeVerts M)
    let w_p (x : Fin n) : Bool := decide (x ∈ W)
    let vmp (x : Fin n) : Bool := decide (x ∈ edgeVerts Mp)
    let wp (x : Fin n) : Bool := decide (x ∈ Wp)
    have hdisj1 : ∀ x ∈ all, ¬ (vm x = true ∧ w_p x = true) := by
      intro x _ ⟨hx1, hx2⟩
      simp only [vm, w_p, decide_eq_true_eq] at hx1 hx2
      exact hW_out x hx2 hx1
    have hdisj2 : ∀ x ∈ all, ¬ (vmp x = true ∧ wp x = true) := by
      intro x _ ⟨hx1, hx2⟩
      simp only [vmp, wp, decide_eq_true_eq] at hx1 hx2
      exact hWp_out x hx2 hx1
    have hvenn := venn_four_disjoint vm w_p vmp wp all hdisj1 hdisj2
    have hlen_all : all.length = n := by simp [all]
    have hlen_vm : (all.filter vm).length = 2 * a' := by
      have h := filter_eq_of_subset_nodup hM.1.2 (List.nodup_finRange n) (p := vm)
        (fun x => by simp [vm])
      rw [edgeVerts_length, hlenM] at h
      exact h.symm
    have hlen_w : (all.filter w_p).length = a' := by
      have h := filter_eq_of_subset_nodup hndW (List.nodup_finRange n) (p := w_p)
        (fun x => by simp [w_p])
      rw [hlenW, hlenM] at h
      exact h.symm
    have hlen_vmp : (all.filter vmp).length = 2 * b' := by
      have h := filter_eq_of_subset_nodup hMp.1.2 (List.nodup_finRange n) (p := vmp)
        (fun x => by simp [vmp])
      rw [edgeVerts_length, hlenMp] at h
      exact h.symm
    have hlen_wp : (all.filter wp).length = b' := by
      have h := filter_eq_of_subset_nodup hndWp (List.nodup_finRange n) (p := wp)
        (fun x => by simp [wp])
      rw [hlenWp, hlenMp] at h
      exact h.symm
    let S := all.filter (fun x => vm x && vmp x)
    let X := all.filter (fun x => w_p x && vmp x)
    let Y := all.filter (fun x => vm x && wp x)
    let Z := all.filter (fun x => w_p x && wp x)
    have hndS : S.Nodup := (List.nodup_finRange n).filter _
    have hndX : X.Nodup := (List.nodup_finRange n).filter _
    have hndY : Y.Nodup := (List.nodup_finRange n).filter _
    have hndZ : Z.Nodup := (List.nodup_finRange n).filter _
    have hSY_le : S.length + Y.length ≤ 2 * a' := by
      have hle1 : (all.filter (fun x => vm x && vmp x)).length + (all.filter (fun x => vm x && wp x)).length ≤
          (all.filter vm).length := by
        have h1 : all.filter (fun x => vm x && vmp x) = (all.filter vm).filter vmp := by
          rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm ..
        have h2 : all.filter (fun x => vm x && wp x) = (all.filter vm).filter wp := by
          rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm ..
        rw [h1, h2]
        apply filter_disjoint_add_le
        intro x _ ⟨hv1, hv2⟩
        exact hdisj2 x (List.mem_finRange x) ⟨hv1, hv2⟩
      change S.length + Y.length ≤ (all.filter vm).length at hle1
      omega
    have hSX_le : S.length + X.length ≤ 2 * b' := by
      have hle1 : (all.filter (fun x => vm x && vmp x)).length + (all.filter (fun x => w_p x && vmp x)).length ≤
          (all.filter vmp).length := by
        have h1 : all.filter (fun x => vm x && vmp x) = (all.filter vmp).filter vm := by
          rw [List.filter_filter]
        have h2 : all.filter (fun x => w_p x && vmp x) = (all.filter vmp).filter w_p := by
          rw [List.filter_filter]
        rw [h1, h2]
        apply filter_disjoint_add_le
        intro x _ ⟨hv1, hv2⟩
        exact hdisj1 x (List.mem_finRange x) ⟨hv1, hv2⟩
      change S.length + X.length ≤ (all.filter vmp).length at hle1
      omega
    have hXZ_le : X.length + Z.length ≤ a' := by
      have hle1 : (all.filter (fun x => w_p x && vmp x)).length + (all.filter (fun x => w_p x && wp x)).length ≤
          (all.filter w_p).length := by
        have h1 : all.filter (fun x => w_p x && vmp x) = (all.filter w_p).filter vmp := by
          rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm ..
        have h2 : all.filter (fun x => w_p x && wp x) = (all.filter w_p).filter wp := by
          rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm ..
        rw [h1, h2]
        apply filter_disjoint_add_le
        intro x _ ⟨hv1, hv2⟩
        exact hdisj2 x (List.mem_finRange x) ⟨hv1, hv2⟩
      change X.length + Z.length ≤ (all.filter w_p).length at hle1
      omega
    have hYZ_le : Y.length + Z.length ≤ b' := by
      have hle1 : (all.filter (fun x => vm x && wp x)).length + (all.filter (fun x => w_p x && wp x)).length ≤
          (all.filter wp).length := by
        have h1 : all.filter (fun x => vm x && wp x) = (all.filter wp).filter vm := by
          rw [List.filter_filter]
        have h2 : all.filter (fun x => w_p x && wp x) = (all.filter wp).filter w_p := by
          rw [List.filter_filter]
        rw [h1, h2]
        apply filter_disjoint_add_le
        intro x _ ⟨hv1, hv2⟩
        exact hdisj1 x (List.mem_finRange x) ⟨hv1, hv2⟩
      change Y.length + Z.length ≤ (all.filter wp).length at hle1
      omega
    have hXY_cap : 1 ≤ X.length → 1 ≤ Y.length → X.length ≤ 2 ∧ Y.length ≤ 2 := by
      intro hx1 hy1
      apply bipartite_cap H (U := X) (V := Y)
      · intro x hxX hxY
        simp only [X, Y, List.mem_filter, Bool.and_eq_true] at hxX hxY
        exact hdisj1 x (List.mem_finRange x) ⟨hxY.2.1, hxX.2.1⟩
      · intro x hx
        simp only [X, List.mem_filter, Bool.and_eq_true, w_p, decide_eq_true_eq] at hx
        apply filter_length_le_one_of_unique _ hndY
        intro y₁ hy₁ y₂ hy₂ hd1 hd2
        simp only [Y, List.mem_filter, Bool.and_eq_true, vm, decide_eq_true_eq] at hy₁ hy₂
        simp only [decide_eq_true_eq] at hd1 hd2
        exact hW_uniq_u x hx.2.1 y₁ hy₁.2.1 y₂ hy₂.2.1 hd1 hd2
      · intro y hy
        simp only [Y, List.mem_filter, Bool.and_eq_true, vm, decide_eq_true_eq] at hy
        apply filter_length_le_one_of_unique _ hndX
        intro x₁ hx₁ x₂ hx₂ hd1 hd2
        simp only [X, List.mem_filter, Bool.and_eq_true, w_p, decide_eq_true_eq] at hx₁ hx₂
        simp only [decide_eq_true_eq] at hd1 hd2
        exact hW_uniq_w y hy.2.1 x₁ hx₁.2.1 x₂ hx₂.2.1 (H.symm hd1) (H.symm hd2)
      · intro x hx
        simp only [X, List.mem_filter, Bool.and_eq_true, vmp, decide_eq_true_eq] at hx
        apply filter_length_le_one_of_unique _ hndY
        intro y₁ hy₁ y₂ hy₂ hd1 hd2
        simp only [Y, List.mem_filter, Bool.and_eq_true, wp, decide_eq_true_eq] at hy₁ hy₂
        simp only [decide_eq_true_eq] at hd1 hd2
        exact hWp_uniq_w x hx.2.2 y₁ hy₁.2.2 y₂ hy₂.2.2 (H.compl.symm hd1) (H.compl.symm hd2)
      · intro y hy
        simp only [Y, List.mem_filter, Bool.and_eq_true, wp, decide_eq_true_eq] at hy
        apply filter_length_le_one_of_unique _ hndX
        intro x₁ hx₁ x₂ hx₂ hd1 hd2
        simp only [X, List.mem_filter, Bool.and_eq_true, vmp, decide_eq_true_eq] at hx₁ hx₂
        simp only [decide_eq_true_eq] at hd1 hd2
        exact hWp_uniq_u y hy.2.2 x₁ hx₁.2.2 x₂ hx₂.2.2 hd1 hd2
      · exact hx1
      · exact hy1
    have hSZ_cap : 1 ≤ S.length → 1 ≤ Z.length → S.length ≤ 2 ∧ Z.length ≤ 2 := by
      intro hs1 hz1
      have hcap : Z.length ≤ 2 ∧ S.length ≤ 2 := by
        apply bipartite_cap H (U := Z) (V := S)
        · intro z hzZ hzS
          simp only [Z, S, List.mem_filter, Bool.and_eq_true] at hzZ hzS
          exact hdisj1 z (List.mem_finRange z) ⟨hzS.2.1, hzZ.2.1⟩
        · intro z hz
          simp only [Z, List.mem_filter, Bool.and_eq_true, w_p, decide_eq_true_eq] at hz
          apply filter_length_le_one_of_unique _ hndS
          intro s₁ hs₁ s₂ hs₂ hd1 hd2
          simp only [S, List.mem_filter, Bool.and_eq_true, vm, decide_eq_true_eq] at hs₁ hs₂
          simp only [decide_eq_true_eq] at hd1 hd2
          exact hW_uniq_u z hz.2.1 s₁ hs₁.2.1 s₂ hs₂.2.1 hd1 hd2
        · intro s hs
          simp only [S, List.mem_filter, Bool.and_eq_true, vm, decide_eq_true_eq] at hs
          apply filter_length_le_one_of_unique _ hndZ
          intro z₁ hz₁ z₂ hz₂ hd1 hd2
          simp only [Z, List.mem_filter, Bool.and_eq_true, w_p, decide_eq_true_eq] at hz₁ hz₂
          simp only [decide_eq_true_eq] at hd1 hd2
          exact hW_uniq_w s hs.2.1 z₁ hz₁.2.1 z₂ hz₂.2.1 (H.symm hd1) (H.symm hd2)
        · intro z hz
          simp only [Z, List.mem_filter, Bool.and_eq_true, wp, decide_eq_true_eq] at hz
          apply filter_length_le_one_of_unique _ hndS
          intro s₁ hs₁ s₂ hs₂ hd1 hd2
          simp only [S, List.mem_filter, Bool.and_eq_true, vmp, decide_eq_true_eq] at hs₁ hs₂
          simp only [decide_eq_true_eq] at hd1 hd2
          exact hWp_uniq_u z hz.2.2 s₁ hs₁.2.2 s₂ hs₂.2.2 hd1 hd2
        · intro s hs
          simp only [S, List.mem_filter, Bool.and_eq_true, vmp, decide_eq_true_eq] at hs
          apply filter_length_le_one_of_unique _ hndZ
          intro z₁ hz₁ z₂ hz₂ hd1 hd2
          simp only [Z, List.mem_filter, Bool.and_eq_true, wp, decide_eq_true_eq] at hz₁ hz₂
          simp only [decide_eq_true_eq] at hd1 hd2
          exact hWp_uniq_w s hs.2.2 z₁ hz₁.2.2 z₂ hz₂.2.2 (H.compl.symm hd1) (H.compl.symm hd2)
        · exact hz1
        · exact hs1
      exact ⟨hcap.2, hcap.1⟩
    have hmain_arith : 3 * a' + 3 * b' ≤ n + S.length + X.length + Y.length + Z.length := by
      change (all.filter vm).length + (all.filter w_p).length +
        (all.filter vmp).length + (all.filter wp).length ≤
        all.length + S.length + X.length + Y.length + Z.length at hvenn
      omega
    have h4_le : 4 ≤ n := vir_both_pos_ge_four H ha' (by omega)
    have h3b_le : 3 * b' ≤ n := betaVIR_le_third H.compl
    refine ⟨h4_le, ?_⟩
    by_cases ha1 : a' = 1
    · left
      refine ⟨?_, h3b_le⟩
      by_cases hb1 : b' = 1
      · omega
      · omega
    · have ha2 : 2 ≤ a' := by omega
      by_cases hz : Z.length = 0
      · by_cases hs : S.length = 0
        · by_cases hx : X.length = 0
          · left; refine ⟨by omega, h3b_le⟩
          · by_cases hy : Y.length = 0
            · left; refine ⟨by omega, h3b_le⟩
            · have hxy := hXY_cap (by omega) (by omega)
              right; refine ⟨ha2, by omega⟩
        · by_cases hx : X.length = 0
          · by_cases hy : Y.length = 0
            · left; refine ⟨by omega, h3b_le⟩
            · left; refine ⟨by omega, h3b_le⟩
          · by_cases hy : Y.length = 0
            · left; refine ⟨by omega, h3b_le⟩
            · have hxy := hXY_cap (by omega) (by omega)
              right; refine ⟨ha2, by omega⟩
      · by_cases hs : S.length = 0
        · by_cases hx : X.length = 0
          · left; refine ⟨by omega, h3b_le⟩
          · by_cases hy : Y.length = 0
            · left; refine ⟨by omega, h3b_le⟩
            · have hxy := hXY_cap (by omega) (by omega)
              right; refine ⟨ha2, by omega⟩
        · have hsz := hSZ_cap (by omega) (by omega)
          by_cases hx : X.length = 0
          · by_cases hy : Y.length = 0
            · right; refine ⟨ha2, by omega⟩
            · right; refine ⟨ha2, by omega⟩
          · by_cases hy : Y.length = 0
            · right; refine ⟨ha2, by omega⟩
            · have hxy := hXY_cap (by omega) (by omega)
              right; refine ⟨ha2, by omega⟩
  by_cases hG : betaVIR G ≤ betaVIR G.compl
  · have hmin : min (betaVIR G) (betaVIR G.compl) = betaVIR G := Nat.min_eq_left hG
    have hmax : max (betaVIR G) (betaVIR G.compl) = betaVIR G.compl := Nat.max_eq_right hG
    dsimp only [a, b]
    rw [hmin, hmax]
    exact main_wlog G hG
  · have hG' : betaVIR G.compl ≤ betaVIR G := by omega
    have hmin : min (betaVIR G) (betaVIR G.compl) = betaVIR G.compl := Nat.min_eq_right hG'
    have hmax : max (betaVIR G) (betaVIR G.compl) = betaVIR G := Nat.max_eq_left hG'
    dsimp only [a, b]
    rw [hmin, hmax]
    have h := main_wlog G.compl (by rw [betaVIR_compl_compl]; exact hG')
    rwa [betaVIR_compl_compl] at h

/-! ## Section 6b: Sufficiency Witnesses, Exact vIR Bounds, and Phase Transition -/

/-- The complete graph `K_n` has `beta^v_IR(K_n) = 0`. -/
theorem betaVIR_completeGraph_zero (n : Nat) : betaVIR (completeGraph n) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply betaVIR_le_of_forall
  intro M ⟨hM, hV⟩
  cases M with
  | nil => simp
  | cons e es =>
    exfalso
    have he : e ∈ e :: es := List.mem_cons_self ..
    have hadj_e : (completeGraph n).adj e.1 e.2 := hM.1 e he
    have hne : e.1 ≠ e.2 := hadj_e
    rcases hV e he with ⟨w, hw_out, hw_prop⟩
    have hw1 : w ≠ e.1 := fun h => hw_out (h ▸ mem_edgeVerts_iff.mpr ⟨e, he, Or.inl rfl⟩)
    have hw2 : w ≠ e.2 := fun h => hw_out (h ▸ mem_edgeVerts_iff.mpr ⟨e, he, Or.inr rfl⟩)
    have hu1 : e.1 ∈ edgeVerts (e :: es) := mem_edgeVerts_iff.mpr ⟨e, he, Or.inl rfl⟩
    have hu2 : e.2 ∈ edgeVerts (e :: es) := mem_edgeVerts_iff.mpr ⟨e, he, Or.inr rfl⟩
    rcases hw_prop with ⟨_, huniq⟩ | ⟨_, huniq⟩
    · exact hne (huniq e.2 hu2 hw2).symm
    · exact hne (huniq e.1 hu1 hw1)

/-- The edgeless graph `K_n^c` has `beta^v_IR(K_n^c) = 0`. -/
theorem betaVIR_completeGraph_compl_zero (n : Nat) : betaVIR (completeGraph n).compl = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply betaVIR_le_of_forall
  intro M ⟨hM, _⟩
  cases M with
  | nil => simp
  | cons e _ =>
    exfalso
    have hadj := hM.1 e (List.mem_cons_self ..)
    exact hadj.2 hadj.1

/-- Realizability when `a = 0` and `3 * b ≤ n`. -/
theorem vir_zero_witness_exists {n b : Nat} (hb : 3 * b ≤ n) :
    ∃ G : SimpleGraph n, 0 ≤ betaVIR G ∧ b ≤ betaVIR G.compl := by
  refine ⟨(disjointP3 n).compl, Nat.zero_le _, ?_⟩
  rw [betaVIR_compl_compl, betaVIR_disjointP3_exact]
  omega

/-- Helper: `edgeVerts (e :: M)` is nodup when `e.1 ≠ e.2`, `e.1, e.2 ∉ edgeVerts M`, and `edgeVerts M` is nodup. -/
private theorem edgeVerts_cons_nodup {n : Nat} {e : Fin n × Fin n} {M : List (Fin n × Fin n)}
    (hne : e.1 ≠ e.2) (h1 : e.1 ∉ edgeVerts M) (h2 : e.2 ∉ edgeVerts M)
    (hnd : (edgeVerts M).Nodup) : (edgeVerts (e :: M)).Nodup := by
  simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
  exact ⟨fun h => (List.mem_cons.mp h).elim hne h1, h2, hnd⟩

/-- Missing vertex `missSym a t` paired in `Mp[2 + t]` for Family 1 (`vIRSymWitness`). -/
def virSymMiss (a t : Nat) : Nat :=
  if a = 2 then 6 + 2 * t
  else if t = 0 then 4
  else if t < a - 2 then 5 + 2 * t
  else 2 * a + 2 + 2 * (t - (a - 2))

private theorem virSymMiss_spec {a b t : Nat} (ha : 2 ≤ a) (_hab : a ≤ b) (ht : t < b - 2) :
    4 ≤ virSymMiss a t ∧ virSymMiss a t + 1 < 2 * b + 2 ∧
    ((a = 2 ∧ 6 ≤ virSymMiss a t) ∨
     (3 ≤ a ∧ (virSymMiss a t = 4 ∨
      (t < a - 2 ∧ 0 < t ∧ 7 ≤ virSymMiss a t ∧ virSymMiss a t + 1 ≤ 2 * a ∧ virSymMiss a t % 2 = 1) ∨
      (a - 2 ≤ t ∧ 2 * a + 2 ≤ virSymMiss a t)))) := by
  by_cases h1 : a = 2
  · have hm : virSymMiss a t = 6 + 2 * t := by unfold virSymMiss; simp [h1]
    rw [hm]
    refine ⟨by omega, by omega, Or.inl ⟨h1, by omega⟩⟩
  · by_cases h2 : t = 0
    · have hm : virSymMiss a t = 4 := by unfold virSymMiss; simp [h1, h2]
      rw [hm]
      refine ⟨by omega, by omega, Or.inr ⟨by omega, Or.inl rfl⟩⟩
    · by_cases h3 : t < a - 2
      · have hm : virSymMiss a t = 5 + 2 * t := by unfold virSymMiss; simp [h1, h2, h3]
        rw [hm]
        refine ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr (Or.inl ⟨h3, by omega, by omega, by omega, by omega⟩)⟩⟩
      · have hm : virSymMiss a t = 2 * a + 2 + 2 * (t - (a - 2)) := by unfold virSymMiss; simp [h1, h2, h3]
        rw [hm]
        refine ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩⟩

private theorem virSymMiss_inj {a b t₁ t₂ : Nat} (ha : 2 ≤ a) (_ht₁ : t₁ < b - 2) (_ht₂ : t₂ < b - 2)
    (hne : t₁ ≠ t₂) :
    virSymMiss a t₁ + 1 < virSymMiss a t₂ ∨ virSymMiss a t₂ + 1 < virSymMiss a t₁ := by
  by_cases h1 : a = 2
  · simp only [virSymMiss, h1, ite_true]; omega
  · by_cases h2a : t₁ = 0 <;> by_cases h2b : t₂ = 0 <;>
    by_cases h3a : t₁ < a - 2 <;> by_cases h3b : t₂ < a - 2 <;>
    simp only [virSymMiss, h1, h2a, h2b, h3a, h3b, ite_true, ite_false] <;> omega

/-- Directed adjacency helper for Family 1 symmetric `vIR` witness `vIRSymWitness a b n`. -/
def virSymDir (a b u v : Nat) : Bool :=
  (6 ≤ u && u < 2 * a + 2 && (u - 6) % 2 == 0 && v == u + 1) ||
  ((u == 2 || u == 3) && 4 ≤ v && v < 2 * b + 2) ||
  ((u == 0 && v == 2) || (u == 1 && v == 3)) ||
  (2 * b + 2 ≤ u && u < 2 * b + a && v == 6 + 2 * (u - (2 * b + 2))) ||
  (2 * b + a ≤ u && u < 3 * b + a - 2 && (v < 2 || (4 ≤ v && v < 2 * b + 2)) &&
    v != virSymMiss a (u - (2 * b + a)))

private theorem virSymDir_ne {a b u v : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : virSymDir a b u v = true) : u ≠ v := by
  simp only [virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at h
  omega

/-- Family 1 (`vIRSymWitness a b n`): realizes `a ≤ beta^v_IR(G)` and `b ≤ beta^v_IR(G^c)`
    for all `2 ≤ a ≤ b` and `a + 3 * b - 2 ≤ n`. -/
def vIRSymWitness (a b n : Nat) (ha : 2 ≤ a) (hab : a ≤ b) : SimpleGraph n where
  adj u v := virSymDir a b u.val v.val = true ∨ virSymDir a b v.val u.val = true
  loopless _ h := h.elim (fun hu => virSymDir_ne ha hab hu rfl)
    (fun hu => virSymDir_ne ha hab hu rfl)
  symm h := h.elim Or.inr Or.inl
  decAdj _ _ := inferInstance

/-- Helper: characterizing `(vIRSymWitness a b n).adj u v` for `u < 2 * b + a` and `v < 2 * a + 2`. -/
private theorem virSym_adj_small_right {a b n : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    {u v : Fin n} (hu01 : u.val < 2) (hv_mem : 2 ≤ v.val ∧ v.val < 2 * a + 2) :
    (vIRSymWitness a b n ha hab).adj u v ↔
      ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 3)) := by
  simp only [vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | h <;> omega
  · intro h
    left; omega

private theorem virSym_adj_u1_right {a b n : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    {u v : Fin n} (hu_lo : 2 * b + 2 ≤ u.val) (hu_hi : u.val < 2 * b + a)
    (hv_mem : 2 ≤ v.val ∧ v.val < 2 * a + 2) :
    (vIRSymWitness a b n ha hab).adj u v ↔ v.val = 6 + 2 * (u.val - (2 * b + 2)) := by
  simp only [vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | h <;> omega
  · intro h
    left; omega

private theorem virSym_adj_u2_right {a b n : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    {u v : Fin n} (hu_lo : 2 * b + a ≤ u.val) (hu_hi : u.val < 3 * b + a - 2)
    (hv_mem : v.val < 2 ∨ (4 ≤ v.val ∧ v.val < 2 * b + 2)) :
    (vIRSymWitness a b n ha hab).adj u v ↔ v.val ≠ virSymMiss a (u.val - (2 * b + a)) := by
  simp only [vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | h <;> omega
  · intro h
    left; omega

/-- Helper: proving `(vIRSymWitness a b n).compl.adj 3 v` for `v ∈ V(Mp)`. -/
private theorem virSym_adj_three_mp {a b n : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    {x : Fin n} (hx : x.val = 0 ∨ x.val = 1 ∨ (4 ≤ x.val ∧ x.val < 2 * b + 2))
    {three : Fin n} (h3 : three.val = 3) :
    (vIRSymWitness a b n ha hab).compl.adj three x ↔ x.val = 0 := by
  change (three ≠ x ∧ ¬ (vIRSymWitness a b n ha hab).adj three x) ↔ x.val = 0
  simp only [vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro ⟨hne, hnot⟩
    rcases hx with h0 | h1 | ⟨h4, h2b⟩
    · exact h0
    · exfalso; apply hnot; right; omega
    · exfalso; apply hnot; left; omega
  · intro h0
    refine ⟨fun h => by rw [h] at h3; omega, fun h => ?_⟩
    rcases h with h | h <;> omega

private theorem virSym_adj_two_mp {a b n : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    {x : Fin n} (hx : x.val = 0 ∨ x.val = 1 ∨ (4 ≤ x.val ∧ x.val < 2 * b + 2))
    {two : Fin n} (h2 : two.val = 2) :
    (vIRSymWitness a b n ha hab).compl.adj two x ↔ x.val = 1 := by
  change (two ≠ x ∧ ¬ (vIRSymWitness a b n ha hab).adj two x) ↔ x.val = 1
  simp only [vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro ⟨hne, hnot⟩
    rcases hx with h0 | h1 | ⟨h4, h2b⟩
    · exfalso; apply hnot; right; omega
    · exact h1
    · exfalso; apply hnot; left; omega
  · intro h1
    refine ⟨fun h => by rw [h] at h2; omega, fun h => ?_⟩
    rcases h with h | h <;> omega

theorem virSymWitness_bounds {a b n : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (hn : a + 3 * b - 2 ≤ n) :
    a ≤ betaVIR (vIRSymWitness a b n ha hab) ∧
    b ≤ betaVIR (vIRSymWitness a b n ha hab).compl := by
  let G := vIRSymWitness a b n ha hab
  constructor
  · let mTail : List (Fin n × Fin n) :=
      (List.finRange (a - 2)).map (fun t =>
        ((⟨6 + 2 * t.val, by have := t.isLt; omega⟩ : Fin n),
         (⟨7 + 2 * t.val, by have := t.isLt; omega⟩ : Fin n)))
    let M : List (Fin n × Fin n) :=
      (⟨2, by omega⟩, ⟨4, by omega⟩) ::
      (⟨3, by omega⟩, ⟨5, by omega⟩) ::
      mTail
    have hM_len : M.length = a := by simp [M, mTail]; omega
    have hM_mem_range : ∀ u ∈ edgeVerts M, 2 ≤ u.val ∧ u.val < 2 * a + 2 := by
      intro u hu
      rcases mem_edgeVerts_iff.mp hu with ⟨e, he, h | h⟩
      · subst h
        simp only [M, mTail, List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | ⟨t, _, rfl⟩
        · simp <;> omega
        · simp <;> omega
        · have := t.isLt; simp; omega
      · subst h
        simp only [M, mTail, List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | ⟨t, _, rfl⟩
        · simp <;> omega
        · simp <;> omega
        · have := t.isLt; simp; omega
    have hM_match : IsMatching G M := by
      constructor
      · intro e he
        simp only [M, mTail, List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | ⟨t, _, rfl⟩
        · left; simp [virSymDir]; omega
        · left; simp [virSymDir]; omega
        · left; simp only [virSymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq]
          have ht := t.isLt
          omega
      · have hnd_tail : (edgeVerts mTail).Nodup := by
          apply edgeVerts_map_nodup (List.nodup_finRange (a - 2))
          · intro i _; simp [Fin.ext_iff]
          · intro i _ j _ hij
            have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
        have h35_not : (⟨3, by omega⟩ : Fin n) ∉ edgeVerts mTail ∧
            (⟨5, by omega⟩ : Fin n) ∉ edgeVerts mTail := by
          constructor <;> intro hmem <;>
            rcases mem_edgeVerts_iff.mp hmem with ⟨e, he, h | h⟩ <;>
            rcases List.mem_map.mp he with ⟨t, _, rfl⟩ <;>
            simp [Fin.ext_iff] at h <;> omega
        have hnd2 : (edgeVerts ((⟨3, by omega⟩, ⟨5, by omega⟩) :: mTail)).Nodup :=
          edgeVerts_cons_nodup (by simp [Fin.ext_iff]) h35_not.1 h35_not.2 hnd_tail
        have h24_not : (⟨2, by omega⟩ : Fin n) ∉
              edgeVerts ((⟨3, by omega⟩, ⟨5, by omega⟩) :: mTail) ∧
            (⟨4, by omega⟩ : Fin n) ∉
              edgeVerts ((⟨3, by omega⟩, ⟨5, by omega⟩) :: mTail) := by
          constructor <;> intro hmem <;>
            rcases mem_edgeVerts_iff.mp hmem with ⟨e, he, h | h⟩ <;>
            simp only [List.mem_cons, mTail, List.mem_map] at he <;>
            rcases he with rfl | ⟨t, _, rfl⟩ <;>
            simp [Fin.ext_iff] at h <;> omega
        exact edgeVerts_cons_nodup (by simp [Fin.ext_iff]) h24_not.1 h24_not.2 hnd2
    have hV : IsVIRMatching G M := by
      refine ⟨hM_match, fun e he => ?_⟩
      simp only [M, mTail, List.mem_cons, List.mem_map] at he
      rcases he with rfl | rfl | ⟨t, _, rfl⟩
      · refine ⟨⟨0, by omega⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro hw; have := hM_mem_range _ hw; simp at this
        · exact (virSym_adj_small_right ha hab (by simp) ⟨by simp, by simp; omega⟩).mpr (Or.inl ⟨rfl, rfl⟩)
        · intro u hu hadj
          have hrg := hM_mem_range u hu
          have := (virSym_adj_small_right ha hab (by simp) hrg).mp hadj
          apply Fin.ext; rcases this with ⟨_, hv⟩ | ⟨h0, _⟩
          · exact hv
          · simp at h0
      · refine ⟨⟨1, by omega⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro hw; have := hM_mem_range _ hw; simp at this
        · exact (virSym_adj_small_right ha hab (by simp) ⟨by simp, by simp; omega⟩).mpr (Or.inr ⟨rfl, rfl⟩)
        · intro u hu hadj
          have hrg := hM_mem_range u hu
          have := (virSym_adj_small_right ha hab (by simp) hrg).mp hadj
          apply Fin.ext; rcases this with ⟨h1, _⟩ | ⟨_, hv⟩
          · simp at h1
          · exact hv
      · refine ⟨⟨2 * b + 2 + t.val, by omega⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro hw; have := hM_mem_range _ hw; simp at this; omega
        · have ht := t.isLt
          exact (virSym_adj_u1_right ha hab (by simp) (by simp; omega) ⟨by simp; omega, by simp; omega⟩).mpr (by simp)
        · intro u hu hadj
          have ht := t.isLt
          have hrg := hM_mem_range u hu
          have hEq := (virSym_adj_u1_right ha hab (by simp) (by simp; omega) hrg).mp hadj
          apply Fin.ext; simp at hEq ⊢; exact hEq
    have hle := le_betaVIR_of_exists hV
    rwa [hM_len] at hle
  · let mpTail : List (Fin n × Fin n) :=
      (List.finRange (b - 2)).map (fun t =>
        ((⟨virSymMiss a t.val, by have := (virSymMiss_spec ha hab t.isLt).2.1; omega⟩ : Fin n),
         (⟨virSymMiss a t.val + 1, by have := (virSymMiss_spec ha hab t.isLt).2.1; omega⟩ : Fin n)))
    let mp0 : Fin n × Fin n :=
      (⟨0, by omega⟩, ⟨if a = 2 then 4 else 6, by by_cases h2 : a = 2 <;> simp [h2] <;> omega⟩)
    let mp1 : Fin n × Fin n :=
      (⟨1, by omega⟩, ⟨if a = 2 then 5 else 2 * a + 1, by by_cases h2 : a = 2 <;> simp [h2] <;> omega⟩)
    let Mp : List (Fin n × Fin n) := mp0 :: mp1 :: mpTail
    have hMp_len : Mp.length = b := by simp [Mp, mpTail]; omega
    have hMp_mem_range : ∀ x ∈ edgeVerts Mp,
        x.val = 0 ∨ x.val = 1 ∨ (4 ≤ x.val ∧ x.val < 2 * b + 2) := by
      intro x hx
      rcases mem_edgeVerts_iff.mp hx with ⟨e, he, h | h⟩
      · subst h
        simp only [Mp, List.mem_cons, mp0, mp1, mpTail, List.mem_map] at he
        rcases he with rfl | rfl | ⟨t, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · have hr := virSymMiss_spec ha hab t.isLt
          dsimp only
          exact Or.inr (Or.inr ⟨hr.1, by omega⟩)
      · subst h
        simp only [Mp, List.mem_cons, mp0, mp1, mpTail, List.mem_map] at he
        rcases he with rfl | rfl | ⟨t, _, rfl⟩
        · right; right; dsimp only; by_cases h2 : a = 2 <;> simp [h2] <;> omega
        · right; right; dsimp only; by_cases h2 : a = 2 <;> simp [h2] <;> omega
        · have hr := virSymMiss_spec ha hab t.isLt
          dsimp only
          exact Or.inr (Or.inr ⟨by omega, hr.2.1⟩)
    have hMp_match : IsMatching G.compl Mp := by
      constructor
      · intro e he
        simp only [Mp, List.mem_cons, mp0, mp1, mpTail, List.mem_map] at he
        rcases he with rfl | rfl | ⟨t, _, rfl⟩
        · change (mp0.1 ≠ mp0.2 ∧ ¬ G.adj mp0.1 mp0.2)
          simp only [G, vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq, bne_iff_ne, decide_eq_true_eq, mp0]
          by_cases h2 : a = 2 <;> simp only [h2, ite_true, ite_false]
          · refine ⟨by simp [Fin.ext_iff], fun h => ?_⟩; rcases h with h | h <;> omega
          · refine ⟨by simp [Fin.ext_iff], fun h => ?_⟩; rcases h with h | h <;> omega
        · change (mp1.1 ≠ mp1.2 ∧ ¬ G.adj mp1.1 mp1.2)
          simp only [G, vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq, bne_iff_ne, decide_eq_true_eq, mp1]
          by_cases h2 : a = 2 <;> simp only [h2, ite_true, ite_false]
          · refine ⟨by simp [Fin.ext_iff], fun h => ?_⟩; rcases h with h | h <;> omega
          · refine ⟨by simp [Fin.ext_iff]; omega, fun h => ?_⟩; rcases h with h | h <;> omega
        · have hr := virSymMiss_spec ha hab t.isLt
          refine ⟨by simp [Fin.ext_iff], fun h => ?_⟩
          simp only [G, vIRSymWitness, virSymDir, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
          rcases h with h | h
          · rcases hr.2.2 with ⟨ha2, h6⟩ | ⟨ha3, hcase⟩
            · omega
            · rcases hcase with hm | ⟨_, _, _, _, hmmod⟩ | ⟨_, hmge⟩ <;> omega
          · omega
      · have hnd_tail : (edgeVerts mpTail).Nodup := by
          apply edgeVerts_map_nodup (List.nodup_finRange (b - 2))
          · intro i _; simp [Fin.ext_iff]
          · intro i _ j _ hij
            have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have hi := virSymMiss_inj ha i.isLt j.isLt hv
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
        have htail_excl : ∀ y ∈ edgeVerts mpTail,
            (a = 2 → y.val ≠ 0 ∧ y.val ≠ 1 ∧ y.val ≠ 4 ∧ y.val ≠ 5) ∧
            (3 ≤ a → y.val ≠ 0 ∧ y.val ≠ 1 ∧ y.val ≠ 6 ∧ y.val ≠ 2 * a + 1) := by
          intro y hy
          rcases mem_edgeVerts_iff.mp hy with ⟨e, he, h | h⟩ <;>
            rcases List.mem_map.mp he with ⟨t, _, rfl⟩ <;>
            have hr := virSymMiss_spec ha hab t.isLt <;>
            subst h <;> dsimp only
          · rcases hr.2.2 with ⟨ha2, h6⟩ | ⟨ha3, hm | ⟨_, _, h7, h2a, _⟩ | ⟨_, hge⟩⟩ <;>
              exact ⟨fun _ => by omega, fun _ => by omega⟩
          · rcases hr.2.2 with ⟨ha2, h6⟩ | ⟨ha3, hm | ⟨_, _, h7, h2a, _⟩ | ⟨_, hge⟩⟩ <;>
              exact ⟨fun _ => by omega, fun _ => by omega⟩
        have hmp1_ne : mp1.1 ≠ mp1.2 := by
          intro heq
          have := congrArg Fin.val heq
          simp only [mp1] at this
          by_cases h2 : a = 2 <;> simp [h2] at this <;> omega
        have hnd1 : (edgeVerts (mp1 :: mpTail)).Nodup := by
          refine edgeVerts_cons_nodup hmp1_ne ?_ ?_ hnd_tail
          · intro hmem
            have hex := htail_excl _ hmem
            by_cases h2 : a = 2
            · exact (hex.1 h2).2.1 rfl
            · exact (hex.2 (by omega)).2.1 rfl
          · intro hmem
            have hex := htail_excl _ hmem
            by_cases h2 : a = 2
            · exact (hex.1 h2).2.2.2 (by simp [mp1, h2])
            · exact (hex.2 (by omega)).2.2.2 (by simp [mp1, h2])
        have hmp0_ne : mp0.1 ≠ mp0.2 := by
          intro heq
          have := congrArg Fin.val heq
          simp only [mp0] at this
          by_cases h2 : a = 2 <;> simp [h2] at this
        have hmp0_not1 : mp0.1 ∉ edgeVerts (mp1 :: mpTail) := by
          intro hmem
          rcases mem_edgeVerts_iff.mp hmem with ⟨e, he, h | h⟩
          · rcases List.mem_cons.mp he with rfl | htail
            · exact absurd (congrArg Fin.val h) (by simp [mp0, mp1])
            · exact ((htail_excl _ (mem_edgeVerts_iff.mpr ⟨e, htail, Or.inl h⟩)).1 |> fun f => by
                by_cases h2 : a = 2
                · exact (f h2).1 rfl
                · exact ((htail_excl _ (mem_edgeVerts_iff.mpr ⟨e, htail, Or.inl h⟩)).2 (by omega)).1 rfl)
          · rcases List.mem_cons.mp he with rfl | htail
            · have hv := congrArg Fin.val h
              simp only [mp0, mp1] at hv
              by_cases h2 : a = 2 <;> simp [h2] at hv
            · exact (by
                by_cases h2 : a = 2
                · exact ((htail_excl _ (mem_edgeVerts_iff.mpr ⟨e, htail, Or.inr h⟩)).1 h2).1 rfl
                · exact ((htail_excl _ (mem_edgeVerts_iff.mpr ⟨e, htail, Or.inr h⟩)).2 (by omega)).1 rfl)
        have hmp0_not2 : mp0.2 ∉ edgeVerts (mp1 :: mpTail) := by
          intro hmem
          rcases mem_edgeVerts_iff.mp hmem with ⟨e, he, h | h⟩
          · rcases List.mem_cons.mp he with rfl | htail
            · have hv := congrArg Fin.val h
              simp only [mp0, mp1] at hv
              by_cases h2 : a = 2 <;> simp [h2] at hv
            · have hex := htail_excl _ (mem_edgeVerts_iff.mpr ⟨e, htail, Or.inl h⟩)
              by_cases h2 : a = 2
              · exact (hex.1 h2).2.2.1 (by simp [mp0, h2])
              · exact (hex.2 (by omega)).2.2.1 (by simp [mp0, h2])
          · rcases List.mem_cons.mp he with rfl | htail
            · have hv := congrArg Fin.val h
              simp only [mp0, mp1] at hv
              by_cases h2 : a = 2 <;> simp [h2] at hv <;> omega
            · have hex := htail_excl _ (mem_edgeVerts_iff.mpr ⟨e, htail, Or.inr h⟩)
              by_cases h2 : a = 2
              · exact (hex.1 h2).2.2.1 (by simp [mp0, h2])
              · exact (hex.2 (by omega)).2.2.1 (by simp [mp0, h2])
        exact edgeVerts_cons_nodup hmp0_ne hmp0_not1 hmp0_not2 hnd1
    have hVp : IsVIRMatching G.compl Mp := by
      refine ⟨hMp_match, fun e he => ?_⟩
      simp only [Mp, List.mem_cons, mp0, mp1, mpTail, List.mem_map] at he
      rcases he with rfl | rfl | ⟨t, _, rfl⟩
      · refine ⟨⟨3, by omega⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro hw; rcases hMp_mem_range _ hw with h | h | h <;> simp at h <;> omega
        · exact (virSym_adj_three_mp ha hab (Or.inl rfl) rfl).mpr rfl
        · intro x hx hadj
          have h0 := (virSym_adj_three_mp ha hab (hMp_mem_range x hx) rfl).mp hadj
          exact Fin.ext h0
      · refine ⟨⟨2, by omega⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro hw; rcases hMp_mem_range _ hw with h | h | h <;> simp at h <;> omega
        · exact (virSym_adj_two_mp ha hab (Or.inr (Or.inl rfl)) rfl).mpr rfl
        · intro x hx hadj
          have h1 := (virSym_adj_two_mp ha hab (hMp_mem_range x hx) rfl).mp hadj
          exact Fin.ext h1
      · refine ⟨⟨2 * b + a + t.val, by omega⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro hw; rcases hMp_mem_range _ hw with h | h | h <;> simp at h <;> omega
        · have hr := virSymMiss_spec ha hab t.isLt
          refine ⟨by simp [Fin.ext_iff]; omega, fun hadj => ?_⟩
          have hm := (virSym_adj_u2_right ha hab (by simp) (by simp; omega)
            (Or.inr ⟨by dsimp only; exact hr.1, by dsimp only; omega⟩)).mp hadj
          simp at hm
        · intro x hx hadj
          rcases hadj with ⟨_, hnot⟩
          have hrg := hMp_mem_range x hx
          have hrg2 : x.val < 2 ∨ (4 ≤ x.val ∧ x.val < 2 * b + 2) := by
            rcases hrg with h | h | h
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr h
          apply Fin.ext
          dsimp only
          by_cases heqv : x.val = virSymMiss a t.val
          · exact heqv
          · exfalso; apply hnot
            exact (virSym_adj_u2_right ha hab (by simp) (by simp; omega) hrg2).mpr (by simp; exact heqv)
    have hle := le_betaVIR_of_exists hVp
    rwa [hMp_len] at hle

/-- Length of `R_2` in Family 2 (`vIRAsymWitness`). -/
def virR2Len (a b : Nat) : Nat := 2 * b - 3 * a

/-- Pool indexing for `S_even ∪ R_2` in Family 2 (`vIRAsymWitness`). -/
def virPoolAt (a idx : Nat) : Nat :=
  if idx < a then 2 * idx else 3 * a + (idx - a)

/-- Missing vertex for `U2[j]` in Family 2 (`vIRAsymWitness`). -/
def virAsymMiss (a j : Nat) : Nat :=
  if j < a then 2 * a + j else virPoolAt a (2 * (j - a))

/-- Second endpoint of `Mp[j]` in Family 2 (`vIRAsymWitness`). -/
def virAsymSnd (a j : Nat) : Nat :=
  if j < a then 2 * j + 1 else virPoolAt a (2 * (j - a) + 1)

private theorem virPoolAt_spec {a b idx : Nat} (_ha : 1 ≤ a) (hab : a ≤ b)
    (hidx : idx < 2 * (b - a)) :
    virPoolAt a idx < 3 * a + virR2Len a b ∧
    (virPoolAt a idx < 2 * a → virPoolAt a idx % 2 = 0) ∧
    ¬ (2 * a ≤ virPoolAt a idx ∧ virPoolAt a idx < 3 * a) := by
  by_cases h1 : idx < a
  · have hv : virPoolAt a idx = 2 * idx := by unfold virPoolAt; simp [h1]
    rw [hv]
    refine ⟨by simp only [virR2Len]; omega, by omega, by omega⟩
  · have hv : virPoolAt a idx = 3 * a + (idx - a) := by unfold virPoolAt; simp [h1]
    rw [hv]
    refine ⟨by simp only [virR2Len]; omega, by omega, by omega⟩

private theorem virPoolAt_strictMono {a i j : Nat} (hlt : i < j) :
    virPoolAt a i < virPoolAt a j := by
  by_cases hi : i < a <;> by_cases hj : j < a <;>
    simp only [virPoolAt, hi, hj, ite_true, ite_false] <;> omega

/-- Directed adjacency helper for Family 2 asymmetric `vIR` witness `vIRAsymWitness a b n`. -/
def virAsymDir (a b u v : Nat) : Bool :=
  (u < 2 * a && u % 2 == 0 && v == u + 1) ||
  (2 * a ≤ u && u < 3 * a && v == 2 * (u - 2 * a)) ||
  (3 * a + virR2Len a b ≤ u && u < 3 * a + virR2Len a b + b &&
    v < 3 * a + virR2Len a b && v != virAsymMiss a (u - (3 * a + virR2Len a b)))

private theorem virAsymDir_ne {a b u v : Nat} (_ha : 1 ≤ a) (_hab : a ≤ b)
    (h : virAsymDir a b u v = true) : u ≠ v := by
  simp only [virAsymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at h
  omega

/-- Family 2 (`vIRAsymWitness a b n`): realizes `a ≤ beta^v_IR(G)` and `b ≤ beta^v_IR(G^c)`
    for all `1 ≤ a ≤ b`, `3 * a + b ≤ n`, and `3 * b ≤ n`. -/
def vIRAsymWitness (a b n : Nat) (ha : 1 ≤ a) (hab : a ≤ b) : SimpleGraph n where
  adj u v := virAsymDir a b u.val v.val = true ∨ virAsymDir a b v.val u.val = true
  loopless _ h := h.elim (fun hu => virAsymDir_ne ha hab hu rfl)
    (fun hu => virAsymDir_ne ha hab hu rfl)
  symm h := h.elim Or.inr Or.inl
  decAdj _ _ := inferInstance

private theorem virAsym_adj_x_m {a b n : Nat} (ha : 1 ≤ a) (hab : a ≤ b)
    {u v : Fin n} (hu_lo : 2 * a ≤ u.val) (hu_hi : u.val < 3 * a) (hv : v.val < 2 * a) :
    (vIRAsymWitness a b n ha hab).adj u v ↔ v.val = 2 * (u.val - 2 * a) := by
  simp only [vIRAsymWitness, virAsymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro h; rcases h with h | h <;> omega
  · intro h; left; omega

private theorem virAsym_adj_u2_mp {a b n : Nat} (ha : 1 ≤ a) (hab : a ≤ b)
    {u v : Fin n} (hu_lo : 3 * a + virR2Len a b ≤ u.val) (hu_hi : u.val < 3 * a + virR2Len a b + b)
    (hv : v.val < 3 * a + virR2Len a b) :
    (vIRAsymWitness a b n ha hab).adj u v ↔
      v.val ≠ virAsymMiss a (u.val - (3 * a + virR2Len a b)) := by
  simp only [vIRAsymWitness, virAsymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro h; rcases h with h | h <;> omega
  · intro h; left; omega

theorem virAsymWitness_bounds {a b n : Nat} (ha : 1 ≤ a) (hab : a ≤ b)
    (h1 : 3 * a + b ≤ n) (h2 : 3 * b ≤ n) :
    a ≤ betaVIR (vIRAsymWitness a b n ha hab) ∧
    b ≤ betaVIR (vIRAsymWitness a b n ha hab).compl := by
  let G := vIRAsymWitness a b n ha hab
  have htot : 3 * a + virR2Len a b + b ≤ n := by
    simp only [virR2Len]; omega
  constructor
  · let M : List (Fin n × Fin n) :=
      (List.finRange a).map (fun i =>
        ((⟨2 * i.val, by have := i.isLt; omega⟩ : Fin n),
         (⟨2 * i.val + 1, by have := i.isLt; omega⟩ : Fin n)))
    have hM_len : M.length = a := by simp [M]
    have hM_mem_range : ∀ u ∈ edgeVerts M, u.val < 2 * a := by
      intro u hu
      rcases mem_edgeVerts_iff.mp hu with ⟨e, he, h | h⟩ <;>
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩ <;>
        subst h <;> have := i.isLt <;> simp <;> omega
    have hM_match : IsMatching G M := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        left; simp only [virAsymDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq]
        have := i.isLt; left; left; simp
      · apply edgeVerts_map_nodup (List.nodup_finRange a)
        · intro i _; simp [Fin.ext_iff]
        · intro i _ j _ hij
          have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
    have hV : IsVIRMatching G M := by
      refine ⟨hM_match, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      have hi := i.isLt
      refine ⟨(⟨2 * a + i.val, by omega⟩ : Fin n), ?_, Or.inl ⟨?_, ?_⟩⟩
      · intro hw; have := hM_mem_range _ hw; simp at this; omega
      · exact (virAsym_adj_x_m ha hab (by simp) (by simp; omega) (by simp)).mpr (by simp)
      · intro u hu hadj
        have hEq := (virAsym_adj_x_m ha hab (by simp) (by simp; omega) (hM_mem_range u hu)).mp hadj
        apply Fin.ext; simp at hEq ⊢; omega
    have hle := le_betaVIR_of_exists hV
    rwa [hM_len] at hle
  · have hmiss_lt : ∀ j : Nat, j < b → virAsymMiss a j < 3 * a + virR2Len a b := by
      intro j hj
      by_cases hja : j < a
      · have hv : virAsymMiss a j = 2 * a + j := by unfold virAsymMiss; simp [hja]
        rw [hv]; omega
      · have hv : virAsymMiss a j = virPoolAt a (2 * (j - a)) := by unfold virAsymMiss; simp [hja]
        rw [hv]
        exact (virPoolAt_spec ha hab (idx := 2 * (j - a)) (by omega)).1
    have hsnd_lt : ∀ j : Nat, j < b → virAsymSnd a j < 3 * a + virR2Len a b := by
      intro j hj
      by_cases hja : j < a
      · have hv : virAsymSnd a j = 2 * j + 1 := by unfold virAsymSnd; simp [hja]
        rw [hv]; omega
      · have hv : virAsymSnd a j = virPoolAt a (2 * (j - a) + 1) := by unfold virAsymSnd; simp [hja]
        rw [hv]
        exact (virPoolAt_spec ha hab (idx := 2 * (j - a) + 1) (by omega)).1
    have hpair_disj : ∀ j₁ j₂ : Nat, j₁ < b → j₂ < b →
        (virAsymMiss a j₁ ≠ virAsymSnd a j₂) ∧
        (j₁ ≠ j₂ → virAsymMiss a j₁ ≠ virAsymMiss a j₂ ∧ virAsymSnd a j₁ ≠ virAsymSnd a j₂) := by
      intro j₁ j₂ hj₁ hj₂
      constructor
      · by_cases h1 : j₁ < a <;> by_cases h2 : j₂ < a
        · simp only [virAsymMiss, virAsymSnd, h1, h2, ite_true]; omega
        · have hm : virAsymMiss a j₁ = 2 * a + j₁ := by unfold virAsymMiss; simp [h1]
          have hs : virAsymSnd a j₂ = virPoolAt a (2 * (j₂ - a) + 1) := by unfold virAsymSnd; simp [h2]
          have hsp := (virPoolAt_spec ha hab (idx := 2 * (j₂ - a) + 1) (by omega)).2.2
          rw [hm, hs]; intro heq; apply hsp; omega
        · have hm : virAsymMiss a j₁ = virPoolAt a (2 * (j₁ - a)) := by unfold virAsymMiss; simp [h1]
          have hs : virAsymSnd a j₂ = 2 * j₂ + 1 := by unfold virAsymSnd; simp [h2]
          have hsp := (virPoolAt_spec ha hab (idx := 2 * (j₁ - a)) (by omega)).2.1
          rw [hm, hs]; omega
        · have hm : virAsymMiss a j₁ = virPoolAt a (2 * (j₁ - a)) := by unfold virAsymMiss; simp [h1]
          have hs : virAsymSnd a j₂ = virPoolAt a (2 * (j₂ - a) + 1) := by unfold virAsymSnd; simp [h2]
          rw [hm, hs]
          intro heq
          by_cases hlt : 2 * (j₁ - a) < 2 * (j₂ - a) + 1
          · exact absurd heq (Nat.ne_of_lt (virPoolAt_strictMono hlt))
          · exact absurd heq.symm (Nat.ne_of_lt (virPoolAt_strictMono (by omega)))
      · intro hne
        constructor
        · by_cases h1 : j₁ < a <;> by_cases h2 : j₂ < a
          · simp only [virAsymMiss, h1, h2, ite_true]; omega
          · have hm1 : virAsymMiss a j₁ = 2 * a + j₁ := by unfold virAsymMiss; simp [h1]
            have hm2 : virAsymMiss a j₂ = virPoolAt a (2 * (j₂ - a)) := by unfold virAsymMiss; simp [h2]
            have hsp := (virPoolAt_spec ha hab (idx := 2 * (j₂ - a)) (by omega)).2.2
            rw [hm1, hm2]; intro heq; apply hsp; omega
          · have hm1 : virAsymMiss a j₁ = virPoolAt a (2 * (j₁ - a)) := by unfold virAsymMiss; simp [h1]
            have hm2 : virAsymMiss a j₂ = 2 * a + j₂ := by unfold virAsymMiss; simp [h2]
            have hsp := (virPoolAt_spec ha hab (idx := 2 * (j₁ - a)) (by omega)).2.2
            rw [hm1, hm2]; intro heq; apply hsp; omega
          · have hm1 : virAsymMiss a j₁ = virPoolAt a (2 * (j₁ - a)) := by unfold virAsymMiss; simp [h1]
            have hm2 : virAsymMiss a j₂ = virPoolAt a (2 * (j₂ - a)) := by unfold virAsymMiss; simp [h2]
            rw [hm1, hm2]; intro heq
            by_cases hlt : j₁ < j₂
            · exact absurd heq (Nat.ne_of_lt (virPoolAt_strictMono (by omega)))
            · exact absurd heq.symm (Nat.ne_of_lt (virPoolAt_strictMono (by omega)))
        · by_cases h1 : j₁ < a <;> by_cases h2 : j₂ < a
          · simp only [virAsymSnd, h1, h2, ite_true]; omega
          · have hs1 : virAsymSnd a j₁ = 2 * j₁ + 1 := by unfold virAsymSnd; simp [h1]
            have hs2 : virAsymSnd a j₂ = virPoolAt a (2 * (j₂ - a) + 1) := by unfold virAsymSnd; simp [h2]
            have hsp := (virPoolAt_spec ha hab (idx := 2 * (j₂ - a) + 1) (by omega)).2.1
            rw [hs1, hs2]; omega
          · have hs1 : virAsymSnd a j₁ = virPoolAt a (2 * (j₁ - a) + 1) := by unfold virAsymSnd; simp [h1]
            have hs2 : virAsymSnd a j₂ = 2 * j₂ + 1 := by unfold virAsymSnd; simp [h2]
            have hsp := (virPoolAt_spec ha hab (idx := 2 * (j₁ - a) + 1) (by omega)).2.1
            rw [hs1, hs2]; omega
          · have hs1 : virAsymSnd a j₁ = virPoolAt a (2 * (j₁ - a) + 1) := by unfold virAsymSnd; simp [h1]
            have hs2 : virAsymSnd a j₂ = virPoolAt a (2 * (j₂ - a) + 1) := by unfold virAsymSnd; simp [h2]
            rw [hs1, hs2]; intro heq
            by_cases hlt : j₁ < j₂
            · exact absurd heq (Nat.ne_of_lt (virPoolAt_strictMono (by omega)))
            · exact absurd heq.symm (Nat.ne_of_lt (virPoolAt_strictMono (by omega)))
    let Mp : List (Fin n × Fin n) :=
      (List.finRange b).map (fun j =>
        ((⟨virAsymMiss a j.val, by have := hmiss_lt j.val j.isLt; omega⟩ : Fin n),
         (⟨virAsymSnd a j.val, by have := hsnd_lt j.val j.isLt; omega⟩ : Fin n)))
    have hMp_len : Mp.length = b := by simp [Mp]
    have hMp_mem_range : ∀ x ∈ edgeVerts Mp, x.val < 3 * a + virR2Len a b := by
      intro x hx
      rcases mem_edgeVerts_iff.mp hx with ⟨e, he, h | h⟩ <;>
        rcases List.mem_map.mp he with ⟨j, _, rfl⟩ <;> subst h
      · exact hmiss_lt j.val j.isLt
      · exact hsnd_lt j.val j.isLt
    have hMp_match : IsMatching G.compl Mp := by
      constructor
      · intro e he
        rcases List.mem_map.mp he with ⟨j, _, rfl⟩
        have hj := j.isLt
        have hm_lt := hmiss_lt j.val hj
        have hs_lt := hsnd_lt j.val hj
        refine ⟨by simp [Fin.ext_iff]; exact (hpair_disj j.val j.val hj hj).1, fun hadj => ?_⟩
        simp only [G, vIRAsymWitness, virAsymDir, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hadj
        by_cases hja : j.val < a
        · have hm : virAsymMiss a j.val = 2 * a + j.val := by unfold virAsymMiss; simp [hja]
          have hs : virAsymSnd a j.val = 2 * j.val + 1 := by unfold virAsymSnd; simp [hja]
          rw [hm, hs] at hadj
          rcases hadj with hadj | hadj <;> omega
        · have hm : virAsymMiss a j.val = virPoolAt a (2 * (j.val - a)) := by unfold virAsymMiss; simp [hja]
          have hs : virAsymSnd a j.val = virPoolAt a (2 * (j.val - a) + 1) := by unfold virAsymSnd; simp [hja]
          have hsp1 := (virPoolAt_spec ha hab (idx := 2 * (j.val - a)) (by omega)).2.2
          have hsp2 := (virPoolAt_spec ha hab (idx := 2 * (j.val - a) + 1) (by omega)).2.2
          have hgap : virPoolAt a (2 * (j.val - a)) < 2 * a →
              virPoolAt a (2 * (j.val - a)) + 1 < virPoolAt a (2 * (j.val - a) + 1) := by
            intro hlt
            have h1 : 2 * (j.val - a) < a := by
              by_cases hlt1 : 2 * (j.val - a) < a
              · exact hlt1
              · have hp1 : virPoolAt a (2 * (j.val - a)) = 3 * a + (2 * (j.val - a) - a) := by
                  unfold virPoolAt; simp [hlt1]
                omega
            have hp1 : virPoolAt a (2 * (j.val - a)) = 2 * (2 * (j.val - a)) := by
              unfold virPoolAt; simp [h1]
            by_cases h2 : 2 * (j.val - a) + 1 < a
            · have hp2 : virPoolAt a (2 * (j.val - a) + 1) = 2 * (2 * (j.val - a) + 1) := by
                unfold virPoolAt; simp [h2]
              omega
            · have hp2 : virPoolAt a (2 * (j.val - a) + 1) = 3 * a + (2 * (j.val - a) + 1 - a) := by
                unfold virPoolAt; simp [h2]
              omega
          have hord := virPoolAt_strictMono (a := a) (i := 2 * (j.val - a)) (j := 2 * (j.val - a) + 1) (by omega)
          rw [hm, hs] at hadj
          rcases hadj with hadj | hadj
          · omega
          · omega
      · apply edgeVerts_map_nodup (List.nodup_finRange b)
        · intro i _; simp [Fin.ext_iff]; exact (hpair_disj i.val i.val i.isLt i.isLt).1
        · intro i _ j _ hij
          have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have h12 := hpair_disj i.val j.val i.isLt j.isLt
          have h21 := hpair_disj j.val i.val j.isLt i.isLt
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff]
          · exact (h12.2 hv).1
          · exact h12.1
          · exact fun h => h21.1 h.symm
          · exact (h12.2 hv).2
    have hVp : IsVIRMatching G.compl Mp := by
      refine ⟨hMp_match, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      have hj := j.isLt
      have hm_lt := hmiss_lt j.val hj
      refine ⟨(⟨3 * a + virR2Len a b + j.val, by omega⟩ : Fin n), ?_, Or.inl ⟨?_, ?_⟩⟩
      · intro hw; have := hMp_mem_range _ hw; simp at this; omega
      · refine ⟨by simp [Fin.ext_iff]; omega, fun hadj => ?_⟩
        have hm := (virAsym_adj_u2_mp ha hab (by simp) (by simp) (by simp; exact hm_lt)).mp hadj
        simp at hm
      · intro x hx hadj
        rcases hadj with ⟨_, hnot⟩
        have hrg := hMp_mem_range x hx
        apply Fin.ext; dsimp only
        by_cases heq : x.val = virAsymMiss a j.val
        · exact heq
        · exfalso; apply hnot
          exact (virAsym_adj_u2_mp ha hab (by simp) (by simp) hrg).mpr (by simp; exact heq)
    have hle := le_betaVIR_of_exists hVp
    rwa [hMp_len] at hle

/-- Exact Feasible Region predicate for `(beta^v_IR(G), beta^v_IR(G^c))`. -/
def IsVIRFeasible (n a b : Nat) : Prop :=
  let lo := min a b
  let hi := max a b
  (lo = 0 → 3 * hi ≤ n) ∧
  (1 ≤ lo → 4 ≤ n ∧ ((3 * lo + hi ≤ n ∧ 3 * hi ≤ n) ∨ (2 ≤ lo ∧ lo + 3 * hi - 2 ≤ n)))

theorem vIR_feasible_sufficiency {n a b : Nat} (hf : IsVIRFeasible n a b) :
    ∃ G : SimpleGraph n, a ≤ betaVIR G ∧ b ≤ betaVIR G.compl := by
  have wlog : ∀ x y : Nat, x ≤ y → IsVIRFeasible n x y →
      ∃ G : SimpleGraph n, x ≤ betaVIR G ∧ y ≤ betaVIR G.compl := by
    intro x y hxy hfx
    simp only [IsVIRFeasible, Nat.min_eq_left hxy, Nat.max_eq_right hxy] at hfx
    by_cases hx0 : x = 0
    · subst hx0
      exact vir_zero_witness_exists (hfx.1 rfl)
    · have hx1 : 1 ≤ x := by omega
      rcases hfx.2 hx1 with ⟨_, ⟨h1, h2⟩ | ⟨hx2, hsym⟩⟩
      · exact ⟨vIRAsymWitness x y n hx1 hxy, virAsymWitness_bounds hx1 hxy h1 h2⟩
      · exact ⟨vIRSymWitness x y n hx2 hxy, virSymWitness_bounds hx2 hxy hsym⟩
  by_cases hab : a ≤ b
  · exact wlog a b hab hf
  · have hba : b ≤ a := by omega
    have hf' : IsVIRFeasible n b a := by
      simp only [IsVIRFeasible, Nat.min_comm, Nat.max_comm] at hf ⊢
      exact hf
    rcases wlog b a hba hf' with ⟨G', hG1, hG2⟩
    exact ⟨G'.compl, hG2, by rw [betaVIR_compl_compl G']; exact hG1⟩

/-- Exact `vIR` Nordhaus-Gaddum Feasible Region Theorem:
    `(a, b)` is downward-closed-realizable iff `IsVIRFeasible n a b`. -/
theorem vIR_feasible_iff (n a b : Nat) :
    IsVIRFeasible n a b ↔ ∃ G : SimpleGraph n, a ≤ betaVIR G ∧ b ≤ betaVIR G.compl := by
  constructor
  · exact vIR_feasible_sufficiency
  · rintro ⟨G, haG, hbG⟩
    have hnec := vIR_feasible_necessity G
    dsimp only at hnec
    change IsVIRFeasible n (betaVIR G) (betaVIR G.compl) at hnec
    have hmin : min a b ≤ min (betaVIR G) (betaVIR G.compl) := by omega
    have hmax : max a b ≤ max (betaVIR G) (betaVIR G.compl) := by omega
    refine ⟨?_, ?_⟩
    · intro hlo0
      by_cases hG0 : min (betaVIR G) (betaVIR G.compl) = 0
      · have := hnec.1 hG0; omega
      · rcases hnec.2 (by omega) with ⟨_, ⟨_, hhi⟩ | ⟨h2, hsym⟩⟩ <;> omega
    · intro hlo1
      rcases hnec.2 (by omega) with ⟨h4, ⟨h1, h2⟩ | ⟨hloG2, hsym⟩⟩
      · exact ⟨h4, Or.inl ⟨by omega, by omega⟩⟩
      · refine ⟨h4, ?_⟩
        by_cases h1eq : min a b = 1
        · left; refine ⟨?_, ?_⟩ <;> omega
        · right; refine ⟨by omega, by omega⟩

/-- Closed-form maximum Nordhaus-Gaddum sum for `beta^v_IR`. -/
def virMaxSum (n : Nat) : Nat :=
  if n ≤ 2 then 0
  else if n = 3 then 1
  else if n ≤ 5 then 2
  else max (n / 3 + (n - n / 3) / 3) ((n + 2) / 4 + (n + 3) / 4)

theorem vIR_ng_sum_exact (n : Nat) :
    (∀ G : SimpleGraph n, 0 ≤ betaVIR G + betaVIR G.compl ∧
      betaVIR G + betaVIR G.compl ≤ virMaxSum n) ∧
    (∃ G0 : SimpleGraph n, betaVIR G0 + betaVIR G0.compl = 0) ∧
    (∃ G1 : SimpleGraph n, betaVIR G1 + betaVIR G1.compl = virMaxSum n) := by
  have hup : ∀ G : SimpleGraph n, betaVIR G + betaVIR G.compl ≤ virMaxSum n := by
    intro G
    have hnec := vIR_feasible_necessity G
    dsimp only at hnec
    let a := min (betaVIR G) (betaVIR G.compl)
    let b := max (betaVIR G) (betaVIR G.compl)
    change (a = 0 → 3 * b ≤ n) ∧
      (1 ≤ a → 4 ≤ n ∧ ((3 * a + b ≤ n ∧ 3 * b ≤ n) ∨ (2 ≤ a ∧ a + 3 * b - 2 ≤ n))) at hnec
    have hsum_eq : betaVIR G + betaVIR G.compl = a + b := by simp [a, b]; omega
    rw [hsum_eq]
    by_cases hn2 : n ≤ 2
    · have h0 : betaVIR G = 0 := by have := betaVIR_le_third G; omega
      have h0c : betaVIR G.compl = 0 := by have := betaVIR_le_third G.compl; omega
      have hms : virMaxSum n = 0 := by unfold virMaxSum; simp [hn2]
      rw [hms]; omega
    · by_cases hn3 : n = 3
      · have ha0 : a = 0 := by
          by_cases ha : a = 0
          · exact ha
          · have := (hnec.2 (by omega)).1; omega
        have h3b := hnec.1 ha0
        have hms : virMaxSum n = 1 := by unfold virMaxSum; simp [hn3]
        rw [hms]; omega
      · by_cases hn5 : n ≤ 5
        · have hms : virMaxSum n = 2 := by unfold virMaxSum; simp [hn2, hn3, hn5]
          rw [hms]
          by_cases ha0 : a = 0
          · have := hnec.1 ha0; omega
          · rcases hnec.2 (by omega) with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
        · have hms : virMaxSum n =
              max (n / 3 + (n - n / 3) / 3) ((n + 2) / 4 + (n + 3) / 4) := by
            unfold virMaxSum; simp [hn2, hn3, hn5]
          rw [hms]
          by_cases ha0 : a = 0
          · have := hnec.1 ha0; omega
          · rcases hnec.2 (by omega) with ⟨_, ⟨h1, h2⟩ | ⟨h2, hsym⟩⟩
            · have hq : a + b ≤ n / 3 + (n - n / 3) / 3 := by
                by_cases hbeq : b = n / 3
                · omega
                · have hblt : b + 1 ≤ n / 3 := by omega
                  omega
              exact Nat.le_trans hq (Nat.le_max_left _ _)
            · have hq : a + b ≤ (n + 2) / 4 + (n + 3) / 4 := by
                by_cases hble : b ≤ (n + 3) / 4
                · omega
                · have hblt : (n + 3) / 4 + 1 ≤ b := by omega
                  omega
              exact Nat.le_trans hq (Nat.le_max_right _ _)
  refine ⟨fun G => ⟨Nat.zero_le _, hup G⟩, ?_, ?_⟩
  · refine ⟨completeGraph n, ?_⟩
    rw [betaVIR_completeGraph_zero, betaVIR_completeGraph_compl_zero]
  · by_cases hn2 : n ≤ 2
    · refine ⟨completeGraph n, ?_⟩
      rw [betaVIR_completeGraph_zero, betaVIR_completeGraph_compl_zero]
      unfold virMaxSum; simp [hn2]
    · by_cases hn3 : n = 3
      · subst hn3
        refine ⟨disjointP3 3, ?_⟩
        have hlo : 1 ≤ betaVIR (disjointP3 3) + betaVIR (disjointP3 3).compl := by
          rw [betaVIR_disjointP3_exact]; omega
        have hhi := hup (disjointP3 3)
        have hms : virMaxSum 3 = 1 := by unfold virMaxSum; simp
        omega
      · by_cases hn5 : n ≤ 5
        · have hf : IsVIRFeasible n 1 1 := by
            refine ⟨by omega, fun _ => ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
          rcases vIR_feasible_sufficiency hf with ⟨G, h1, h2⟩
          have hhi := hup G
          have hms : virMaxSum n = 2 := by unfold virMaxSum; simp [hn2, hn3, hn5]
          exact ⟨G, by omega⟩
        · have hms : virMaxSum n =
              max (n / 3 + (n - n / 3) / 3) ((n + 2) / 4 + (n + 3) / 4) := by
            unfold virMaxSum; simp [hn2, hn3, hn5]
          have hf1 : IsVIRFeasible n ((n - n / 3) / 3) (n / 3) := by
            have hle : (n - n / 3) / 3 ≤ n / 3 := by omega
            simp only [IsVIRFeasible, Nat.min_eq_left hle, Nat.max_eq_right hle]
            exact ⟨by omega, fun _ => ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
          have hf2 : IsVIRFeasible n ((n + 2) / 4) ((n + 3) / 4) := by
            have hle : (n + 2) / 4 ≤ (n + 3) / 4 := by omega
            simp only [IsVIRFeasible, Nat.min_eq_left hle, Nat.max_eq_right hle]
            exact ⟨by omega, fun _ => ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩
          by_cases hcmp : n / 3 + (n - n / 3) / 3 ≥ (n + 2) / 4 + (n + 3) / 4
          · rcases vIR_feasible_sufficiency hf1 with ⟨G, h1, h2⟩
            have hhi := hup G
            exact ⟨G, by omega⟩
          · rcases vIR_feasible_sufficiency hf2 with ⟨G, h1, h2⟩
            have hhi := hup G
            exact ⟨G, by omega⟩

/-- Asymmetric product objective `b * min b ⌊(n - b)/3⌋` at parameter `b`. -/
def virAsymProdAt (n b : Nat) : Nat :=
  b * min b ((n - b) / 3)

/-- Closed-form maximum Nordhaus-Gaddum product for `beta^v_IR`. -/
def virMaxProd (n : Nat) : Nat :=
  if n ≤ 3 then 0
  else if n ≤ 5 then 1
  else max (((n + 2) / 4) * ((n + 3) / 4))
    (max (virAsymProdAt n (n / 3))
      (max (virAsymProdAt n (n / 3 - 1)) (virAsymProdAt n (n / 3 - 2))))

private theorem virAsymProdAt_step3 {n b : Nat} (hb : b + 3 ≤ n / 3) :
    virAsymProdAt n b ≤ virAsymProdAt n (b + 3) := by
  unfold virAsymProdAt
  let q := (n - b) / 3
  have hq1 : (n - (b + 3)) / 3 = q - 1 := by omega
  rw [hq1]
  by_cases hbq : b ≤ q - 1
  · have hm1 : min b q = b := by omega
    have hm2 : min (b + 3) (q - 1) ≥ b := by omega
    rw [hm1]
    exact Nat.mul_le_mul (by omega) hm2
  · by_cases hbeqq : b = q
    · have hqpos : 7 ≤ q := by omega
      have hm1 : min b q = b := by omega
      have hm2 : min (b + 3) (q - 1) = b - 1 := by omega
      rw [hm1, hm2]
      have hsub : b * b ≤ (b + 3) * (b - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ b by omega)
        have h6k : 7 + k - 1 = 6 + k := by omega
        rw [h6k]
        have h1 : (7 + k) * (7 + k) = 49 + 14 * k + k * k := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        have h2 : (7 + k + 3) * (6 + k) = 60 + 16 * k + k * k := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      exact hsub
    · have hlt : q < b := by omega
      have hm1 : min b q = q := by omega
      have hm2 : min (b + 3) (q - 1) = q - 1 := by omega
      rw [hm1, hm2]
      have hq3 : b + 3 < 3 * q := by omega
      have hqpos : 1 ≤ q := by omega
      obtain ⟨q1, hqeq⟩ := Nat.exists_eq_add_of_le hqpos
      rw [hqeq]
      have hsub1 : 1 + q1 - 1 = q1 := by omega
      rw [hsub1]
      have hl : b * (1 + q1) = b + b * q1 := by simp [Nat.mul_add]
      have hr : (b + 3) * q1 = b * q1 + 3 * q1 := by simp [Nat.add_mul]
      rw [hl, hr]
      omega

private theorem virAsymProdAt_le_top3 {n b : Nat} (hb : b ≤ n / 3) :
    virAsymProdAt n b ≤ max (virAsymProdAt n (n / 3))
      (max (virAsymProdAt n (n / 3 - 1)) (virAsymProdAt n (n / 3 - 2))) := by
  let rec go : ∀ k b : Nat, b + k = n / 3 →
      virAsymProdAt n b ≤ max (virAsymProdAt n (n / 3))
        (max (virAsymProdAt n (n / 3 - 1)) (virAsymProdAt n (n / 3 - 2)))
    | 0, b, heq => by
      have : b = n / 3 := by omega
      rw [this]; exact Nat.le_max_left _ _
    | 1, b, heq => by
      have : b = n / 3 - 1 := by omega
      rw [this]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    | 2, b, heq => by
      have : b = n / 3 - 2 := by omega
      rw [this]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    | k + 3, b, heq => by
      have hstep := virAsymProdAt_step3 (n := n) (b := b) (by omega)
      have hrec := go k (b + 3) (by omega)
      exact Nat.le_trans hstep hrec
  exact go (n / 3 - b) b (by omega)

theorem vIR_ng_prod_exact (n : Nat) :
    (∀ G : SimpleGraph n, 0 ≤ betaVIR G * betaVIR G.compl ∧
      betaVIR G * betaVIR G.compl ≤ virMaxProd n) ∧
    (∃ G0 : SimpleGraph n, betaVIR G0 * betaVIR G0.compl = 0) ∧
    (∃ G1 : SimpleGraph n, betaVIR G1 * betaVIR G1.compl = virMaxProd n) := by
  have hup : ∀ G : SimpleGraph n, betaVIR G * betaVIR G.compl ≤ virMaxProd n := by
    intro G
    have hnec := vIR_feasible_necessity G
    dsimp only at hnec
    let a := min (betaVIR G) (betaVIR G.compl)
    let b := max (betaVIR G) (betaVIR G.compl)
    change (a = 0 → 3 * b ≤ n) ∧
      (1 ≤ a → 4 ≤ n ∧ ((3 * a + b ≤ n ∧ 3 * b ≤ n) ∨ (2 ≤ a ∧ a + 3 * b - 2 ≤ n))) at hnec
    have hmul_eq : betaVIR G * betaVIR G.compl = a * b := by
      by_cases hle : betaVIR G ≤ betaVIR G.compl
      · simp [a, b, Nat.min_eq_left hle, Nat.max_eq_right hle]
      · have hle' : betaVIR G.compl ≤ betaVIR G := by omega
        simp [a, b, Nat.min_eq_right hle', Nat.max_eq_left hle', Nat.mul_comm]
    rw [hmul_eq]
    by_cases hn3 : n ≤ 3
    · have ha0 : a = 0 := by
        by_cases ha : a = 0
        · exact ha
        · have := (hnec.2 (by omega)).1; omega
      rw [ha0]; simp [virMaxProd, hn3]
    · by_cases hn5 : n ≤ 5
      · have hmp : virMaxProd n = 1 := by unfold virMaxProd; simp [hn3, hn5]
        rw [hmp]
        by_cases ha0 : a = 0
        · rw [ha0]; omega
        · rcases hnec.2 (by omega) with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩
          · have ha1 : a = 1 := by omega
            have hb1 : b = 1 := by omega
            rw [ha1, hb1]
            omega
          · omega
      · have hmp : virMaxProd n = max (((n + 2) / 4) * ((n + 3) / 4))
            (max (virAsymProdAt n (n / 3))
              (max (virAsymProdAt n (n / 3 - 1)) (virAsymProdAt n (n / 3 - 2)))) := by
          unfold virMaxProd; simp [hn3, hn5]
        rw [hmp]
        by_cases ha0 : a = 0
        · rw [ha0]; simp
        · rcases hnec.2 (by omega) with ⟨_, ⟨h1, h2⟩ | ⟨_, hsym⟩⟩
          · have hle_ab : a ≤ b := by omega
            have hle_a : a ≤ min b ((n - b) / 3) := by omega
            have h11 : a * b ≤ virAsymProdAt n b := by
              rw [Nat.mul_comm]
              exact Nat.mul_le_mul_left b hle_a
            have htop := virAsymProdAt_le_top3 (n := n) (b := b) (by omega)
            exact Nat.le_trans (Nat.le_trans h11 htop) (Nat.le_max_right _ _)
          · have hle_ab : a ≤ b := by omega
            have hsym_le : a * b ≤ ((n + 2) / 4) * ((n + 3) / 4) := by
              let p := (n + 2) / 4
              let q := (n + 3) / 4
              by_cases hbq : b ≤ q
              · have hap : a ≤ p := by omega
                exact Nat.mul_le_mul hap hbq
              · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show q ≤ b by omega)
                have hd1 : 1 ≤ d := by omega
                have had : a + d ≤ p := by omega
                have haq : a ≤ q := by omega
                calc a * b = a * (q + d) := by rw [hd]
                  _ = a * q + a * d := Nat.mul_add a q d
                  _ ≤ a * q + q * d := Nat.add_le_add_left (Nat.mul_le_mul_right d haq) (a * q)
                  _ = a * q + d * q := by rw [Nat.mul_comm q d]
                  _ = (a + d) * q := (Nat.add_mul a d q).symm
                  _ ≤ p * q := Nat.mul_le_mul_right q had
            exact Nat.le_trans hsym_le (Nat.le_max_left _ _)
  refine ⟨fun G => ⟨Nat.zero_le _, hup G⟩, ?_, ?_⟩
  · refine ⟨completeGraph n, ?_⟩
    rw [betaVIR_completeGraph_zero, betaVIR_completeGraph_compl_zero]
  · by_cases hn3 : n ≤ 3
    · refine ⟨completeGraph n, ?_⟩
      rw [betaVIR_completeGraph_zero, betaVIR_completeGraph_compl_zero]
      unfold virMaxProd; simp [hn3]
    · by_cases hn5 : n ≤ 5
      · have hf : IsVIRFeasible n 1 1 := by
          refine ⟨by omega, fun _ => ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
        rcases vIR_feasible_sufficiency hf with ⟨G, h1, h2⟩
        have hhi := hup G
        have hlo : 1 ≤ betaVIR G * betaVIR G.compl := Nat.mul_pos h1 h2
        have hmp : virMaxProd n = 1 := by unfold virMaxProd; simp [hn3, hn5]
        exact ⟨G, by omega⟩
      · have hmp : virMaxProd n = max (((n + 2) / 4) * ((n + 3) / 4))
            (max (virAsymProdAt n (n / 3))
              (max (virAsymProdAt n (n / 3 - 1)) (virAsymProdAt n (n / 3 - 2)))) := by
          unfold virMaxProd; simp [hn3, hn5]
        let p := (n + 2) / 4
        let q := (n + 3) / 4
        have hsym_witness : ∃ Gs : SimpleGraph n, p * q ≤ betaVIR Gs * betaVIR Gs.compl := by
          have hf : IsVIRFeasible n p q := by
            have hle : p ≤ q := by simp [p, q]; omega
            simp only [IsVIRFeasible, Nat.min_eq_left hle, Nat.max_eq_right hle]
            exact ⟨by simp [p, q]; omega, fun _ => ⟨by omega, Or.inr ⟨by simp [p]; omega, by simp [p, q]; omega⟩⟩⟩
          rcases vIR_feasible_sufficiency hf with ⟨Gs, hs1, hs2⟩
          exact ⟨Gs, Nat.mul_le_mul hs1 hs2⟩
        have hasym_witness : ∀ bk : Nat, bk ≤ n / 3 → p * q ≤ virAsymProdAt n bk →
            ∃ Ga : SimpleGraph n, virAsymProdAt n bk ≤ betaVIR Ga * betaVIR Ga.compl := by
          intro bk hbk hbeat
          have hp2 : 2 ≤ p := by simp [p]; omega
          have hq2 : 2 ≤ q := by simp [q]; omega
          have hpos : 4 ≤ virAsymProdAt n bk := by
            have h4pq : 4 ≤ p * q := Nat.mul_le_mul hp2 hq2
            omega
          have hbk1 : 1 ≤ bk := by
            by_cases h0 : bk = 0
            · simp [virAsymProdAt, h0] at hpos
            · omega
          let ak := min bk ((n - bk) / 3)
          have hak1 : 1 ≤ ak := by
            by_cases h0 : ak = 0
            · have h0' : min bk ((n - bk) / 3) = 0 := h0
              have : virAsymProdAt n bk = 0 := by simp [virAsymProdAt, h0']
              omega
            · omega
          have hf : IsVIRFeasible n ak bk := by
            have hle : ak ≤ bk := by simp [ak]; omega
            simp only [IsVIRFeasible, Nat.min_eq_left hle, Nat.max_eq_right hle]
            exact ⟨by omega, fun _ => ⟨by omega, Or.inl ⟨by simp [ak]; omega, by omega⟩⟩⟩
          rcases vIR_feasible_sufficiency hf with ⟨Ga, ha1, ha2⟩
          exact ⟨Ga, by rw [virAsymProdAt, Nat.mul_comm]; exact Nat.mul_le_mul ha1 ha2⟩
        let a0 := virAsymProdAt n (n / 3)
        let a1 := virAsymProdAt n (n / 3 - 1)
        let a2 := virAsymProdAt n (n / 3 - 2)
        by_cases h1 : max a0 (max a1 a2) ≤ p * q
        · rcases hsym_witness with ⟨Gs, hGs⟩
          have hhi := hup Gs
          have heqv : virMaxProd n = p * q := by rw [hmp]; exact Nat.max_eq_left h1
          exact ⟨Gs, by omega⟩
        · by_cases ha0max : max a1 a2 ≤ a0
          · have hbeat : p * q ≤ a0 := by omega
            rcases hasym_witness (n / 3) (by omega) hbeat with ⟨Ga, hGa⟩
            have hhi := hup Ga
            have heqv : virMaxProd n = a0 := by
              rw [hmp]
              have hlt1 : p * q ≤ max a0 (max a1 a2) := by omega
              have he1 : max (p * q) (max a0 (max a1 a2)) = max a0 (max a1 a2) := Nat.max_eq_right hlt1
              have he2 : max a0 (max a1 a2) = a0 := Nat.max_eq_left ha0max
              exact he1.trans he2
            exact ⟨Ga, by omega⟩
          · by_cases ha1max : a2 ≤ a1
            · have hbeat : p * q ≤ a1 := by omega
              rcases hasym_witness (n / 3 - 1) (by omega) hbeat with ⟨Ga, hGa⟩
              have hhi := hup Ga
              have heqv : virMaxProd n = a1 := by
                rw [hmp]
                have hlt1 : p * q ≤ max a0 (max a1 a2) := by omega
                have he1 : max (p * q) (max a0 (max a1 a2)) = max a0 (max a1 a2) := Nat.max_eq_right hlt1
                have he2 : max a0 (max a1 a2) = max a1 a2 := Nat.max_eq_right (by omega)
                have he3 : max a1 a2 = a1 := Nat.max_eq_left ha1max
                exact he1.trans (he2.trans he3)
              exact ⟨Ga, by omega⟩
            · have hbeat : p * q ≤ a2 := by omega
              rcases hasym_witness (n / 3 - 2) (by omega) hbeat with ⟨Ga, hGa⟩
              have hhi := hup Ga
              have heqv : virMaxProd n = a2 := by
                rw [hmp]
                have hlt1 : p * q ≤ max a0 (max a1 a2) := by omega
                have he1 : max (p * q) (max a0 (max a1 a2)) = max a0 (max a1 a2) := Nat.max_eq_right hlt1
                have he2 : max a0 (max a1 a2) = max a1 a2 := Nat.max_eq_right (by omega)
                have he3 : max a1 a2 = a2 := Nat.max_eq_right (by omega)
                exact he1.trans (he2.trans he3)
              exact ⟨Ga, by omega⟩

private theorem vir_quad_59 (n : Nat) (hn : 59 ≤ n) :
    27 * ((n + 2) * (n + 3)) < 16 * ((n - 2) * (2 * n - 6)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hl1 : 59 + k + 2 = 61 + k := by omega
  have hl2_eq : 59 + k + 3 = 62 + k := by omega
  have hr1 : 59 + k - 2 = 57 + k := by omega
  have hr2_eq : 2 * (59 + k) - 6 = 112 + 2 * k := by omega
  rw [hl1, hl2_eq, hr1, hr2_eq]
  have hkk : k * (2 * k) = 2 * (k * k) := Nat.mul_left_comm k 2 k
  have hl2 : (61 + k) * (62 + k) = 3782 + 123 * k + k * k := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have hr2 : (57 + k) * (112 + 2 * k) = 6384 + 226 * k + 2 * (k * k) := by
    simp only [Nat.add_mul, Nat.mul_add, hkk]; omega
  rw [hl2, hr2]
  omega

/-- Asymmetric `vIR` Phase Transition Theorem:
    Asymmetric Family 2 first strictly beats symmetric Family 1 in BOTH sum (`12 < 13`)
    and product (`36 < 40`) at `n = 24`, and strictly dominates for EVERY `n ≥ 39`. -/
theorem vir_asymmetric_phase_transition :
    ((24 + 2) / 4 + (24 + 3) / 4 < 24 / 3 + (24 - 24 / 3) / 3 ∧
     ((24 + 2) / 4) * ((24 + 3) / 4) < virAsymProdAt 24 (24 / 3)) ∧
    (∀ n : Nat, 39 ≤ n →
      ((n + 2) / 4 + (n + 3) / 4 < n / 3 + (n - n / 3) / 3 ∧
       ((n + 2) / 4) * ((n + 3) / 4) < virAsymProdAt n (n / 3))) := by
  refine ⟨⟨by decide, by decide⟩, fun n hn => ⟨by omega, ?_⟩⟩
  by_cases hn58 : n ≤ 58
  · have hsmall : ∀ k : Fin 20,
        let m := 39 + k.val
        ((m + 2) / 4) * ((m + 3) / 4) < virAsymProdAt m (m / 3) := by
      decide
    have := hsmall ⟨n - 39, by omega⟩
    dsimp only at this
    have heq : 39 + (n - 39) = n := by omega
    rwa [heq] at this
  · have h59 : 59 ≤ n := by omega
    let p1 := (n + 2) / 4
    let p2 := (n + 3) / 4
    let q := n / 3
    let r := (n - n / 3) / 3
    have hr_le_q : r ≤ q := by simp [q, r]; omega
    have hav : virAsymProdAt n q = q * r := by
      simp only [virAsymProdAt, q, r]
      rw [Nat.min_eq_right hr_le_q]
    rw [hav]
    have h4p1 : 4 * p1 ≤ n + 2 := by simp [p1]; omega
    have h4p2 : 4 * p2 ≤ n + 3 := by simp [p2]; omega
    have h16p : 16 * (p1 * p2) ≤ (n + 2) * (n + 3) := by
      calc 16 * (p1 * p2) = (4 * 4) * (p1 * p2) := by rfl
        _ = (4 * p1) * (4 * p2) := (Nat.mul_mul_mul_comm 4 p1 4 p2).symm
        _ ≤ (n + 2) * (n + 3) := Nat.mul_le_mul h4p1 h4p2
    have h3q : n - 2 ≤ 3 * q := by simp [q]; omega
    have h9r : 2 * n - 6 ≤ 9 * r := by simp [r]; omega
    have h27qr : (n - 2) * (2 * n - 6) ≤ 27 * (q * r) := by
      calc (n - 2) * (2 * n - 6) ≤ (3 * q) * (9 * r) := Nat.mul_le_mul h3q h9r
        _ = (3 * 9) * (q * r) := Nat.mul_mul_mul_comm 3 q 9 r
        _ = 27 * (q * r) := rfl
    have hquad := vir_quad_59 n h59
    have h432l : 432 * (p1 * p2) ≤ 27 * ((n + 2) * (n + 3)) := by
      have : 432 * (p1 * p2) = 27 * (16 * (p1 * p2)) := by omega
      rw [this]
      exact Nat.mul_le_mul_left 27 h16p
    have h432r : 16 * ((n - 2) * (2 * n - 6)) ≤ 432 * (q * r) := by
      have : 432 * (q * r) = 16 * (27 * (q * r)) := by omega
      rw [this]
      exact Nat.mul_le_mul_left 16 h27qr
    change p1 * p2 < q * r
    omega

end Section4PMatchings
