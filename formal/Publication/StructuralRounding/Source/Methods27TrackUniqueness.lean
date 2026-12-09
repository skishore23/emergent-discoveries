import Publication.StructuralRounding.Source.Methods27Transfer

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

theorem consecutive_members {α : Type} {xs : List α} {x y : α}
    (h : consecutive xs x y) : x ∈ xs ∧ y ∈ xs := by
  obtain ⟨u,v,rfl⟩ := h
  simp

theorem consecutive_out_unique {α : Type} (xs : List α) (hn : xs.Nodup)
    {x y z : α} (hy : consecutive xs x y) (hz : consecutive xs x z) : z = y := by
  induction xs with
  | nil => exact (consecutive_empty _ _ hy).elim
  | cons a xs ih =>
    have hn' := List.nodup_cons.mp hn
    rcases (consecutive_cons a xs x y).mp hy with ⟨he,u,hu⟩ | hy
    · rcases (consecutive_cons a xs x z).mp hz with ⟨_,v,hv⟩ | hz
      · exact (List.cons.inj (hv.symm.trans hu)).1
      · exact (hn'.1 (he ▸ (consecutive_members hz).1)).elim
    · rcases (consecutive_cons a xs x z).mp hz with ⟨he,_,_⟩ | hz
      · exact (hn'.1 (he ▸ (consecutive_members hy).1)).elim
      · exact ih hn'.2 hy hz

theorem consecutive_in_unique {α : Type} (xs : List α) (hn : xs.Nodup)
    {x y z : α} (hy : consecutive xs x y) (hz : consecutive xs z y) : z = x := by
  induction xs with
  | nil => exact (consecutive_empty _ _ hy).elim
  | cons a xs ih =>
    have hn' := List.nodup_cons.mp hn
    rcases (consecutive_cons a xs x y).mp hy with ⟨he,u,hu⟩ | hy
    · rcases (consecutive_cons a xs z y).mp hz with ⟨he',_,_⟩ | hz
      · exact he'.trans he.symm
      · have hy' := (consecutive_members hz).2
        rw [hu] at hy'
        have hz' := (consecutive_members hz).1
        rw [hu] at hz'
        have hz'' : a ≠ z := fun hh => hn'.1 (hh ▸ (consecutive_members hz).1)
        have hny := (List.nodup_cons.mp (hu ▸ hn'.2)).1
        rcases (consecutive_cons y u z y).mp (hu ▸ hz) with ⟨_,v,hv⟩ | hh
        · exact (hny (hv ▸ List.mem_cons_self)).elim
        · exact (hny (consecutive_members hh).2).elim
    · rcases (consecutive_cons a xs z y).mp hz with ⟨_,u,hu⟩ | hz
      · have hny := (List.nodup_cons.mp (hu ▸ hn'.2)).1
        rcases (consecutive_cons y u x y).mp (hu ▸ hy) with ⟨_,v,hv⟩ | hh
        · exact (hny (hv ▸ List.mem_cons_self)).elim
        · exact (hny (consecutive_members hh).2).elim
      · exact ih hn'.2 hy hz

abbrev TrackKey (n : ℕ) := (Fin n × Fin n) ⊕ Bool

def trackList {n : ℕ} (b c e : Fin n) : TrackKey n → List (Token n)
  | .inl (u,v) => [old u] ++ List.ofFn (wire u v) ++ [old v]
  | .inr false => [old b] ++ List.ofFn bridge ++ [old c]
  | .inr true => [old e] ++ List.ofFn tail

def trackValid {n : ℕ} (A : Fin n → Fin n → Prop) : TrackKey n → Prop
  | .inl (u,v) => u ≠ v ∧ A u v
  | .inr _ => True

def home {n : ℕ} : Token n → Option (TrackKey n)
  | .inl _ => none
  | .inr (.inl (u,v,_)) => some (.inl (u,v))
  | .inr (.inr (.inl _)) => some (.inr false)
  | .inr (.inr (.inr _)) => some (.inr true)

theorem host_track {n : ℕ} (A : Fin n → Fin n → Prop) (b c e : Fin n) (x y : Token n) :
    host A b c e x y ↔ ∃ k, trackValid A k ∧ consecutive (trackList b c e k) x y := by
  constructor
  · rintro (⟨u,v,hn,ha,h⟩ | h | h)
    · exact ⟨.inl (u,v),⟨hn,ha⟩,h⟩
    · exact ⟨.inr false,trivial,h⟩
    · exact ⟨.inr true,trivial,h⟩
  · rintro ⟨k,hk,h⟩
    rcases k with ⟨u,v⟩ | f
    · exact .inl ⟨u,v,hk.1,hk.2,h⟩
    · cases f
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem track_nodup {n : ℕ} {A : Fin n → Fin n → Prop} {b c e : Fin n} {k : TrackKey n}
    (hb : b ≠ c) (hk : trackValid A k) : (trackList b c e k).Nodup := by
  rcases k with ⟨u,v⟩ | f
  · have hn : u ≠ v := hk.1
    simp [trackList,List.nodup_cons,old,wire,hn]
  · cases f
    · simp [trackList,List.nodup_cons,old,bridge,hb]
    · simp [trackList,List.nodup_cons,old,tail]

theorem track_home {n : ℕ} {b c e : Fin n} {k key : TrackKey n} {x : Token n}
    (hh : home x = some key) (hx : x ∈ trackList b c e k) : key = k := by
  rcases k with ⟨u,v⟩ | f
  · change x ∈ [old u] ++ List.ofFn (wire u v) ++ [old v] at hx
    rw [wire_expand] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [home,old,wire]
  · cases f
    · change x ∈ [old b] ++ List.ofFn bridge ++ [old c] at hx
      rw [bridge_expand] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [home,old,bridge]
    · change x ∈ [old e] ++ List.ofFn tail at hx
      rw [tail_expand] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [home,old,tail]

theorem track_private_edge {n : ℕ} {b c e : Fin n} {k : TrackKey n} {x y : Token n}
    (h : consecutive (trackList b c e k) x y) :
    (∃ key, home x = some key) ∨ (∃ key, home y = some key) := by
  rcases k with ⟨u,v⟩ | f
  · change consecutive ([old u] ++ List.ofFn (wire u v) ++ [old v]) x y at h
    rw [wire_expand] at h
    simp only [consecutive_pair_cons,consecutive_single,or_false] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩
  · cases f
    · change consecutive ([old b] ++ List.ofFn bridge ++ [old c]) x y at h
      rw [bridge_expand] at h
      simp only [consecutive_pair_cons,consecutive_single,or_false] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩
    · change consecutive ([old e] ++ List.ofFn tail) x y at h
      rw [tail_expand] at h
      simp only [consecutive_pair_cons,consecutive_single,or_false] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

theorem host_local_unique {n : ℕ} {A : Fin n → Fin n → Prop} {b c e : Fin n}
    (hb : b ≠ c) (x y : Token n) (h : host A b c e x y) :
    (∀ z, host A b c e x z → z = y) ∨ (∀ z, host A b c e z y → z = x) := by
  obtain ⟨k,hk,hxy⟩ := (host_track A b c e x y).mp h
  rcases track_private_edge hxy with ⟨key,hx⟩ | ⟨key,hy⟩
  · left
    intro z hz
    obtain ⟨j,_,hxz⟩ := (host_track A b c e x z).mp hz
    have hkj : k = j := (track_home hx (consecutive_members hxy).1).symm.trans
      (track_home hx (consecutive_members hxz).1)
    subst j
    exact consecutive_out_unique _ (track_nodup hb hk) hxy hxz
  · right
    intro z hz
    obtain ⟨j,_,hzy⟩ := (host_track A b c e z y).mp hz
    have hkj : k = j := (track_home hy (consecutive_members hxy).2).symm.trans
      (track_home hy (consecutive_members hzy).2)
    subst j
    exact consecutive_in_unique _ (track_nodup hb hk) hxy hzy

theorem host_shortcut_free {n : ℕ} {A : Fin n → Fin n → Prop} {a b c e : Fin n}
    (hb : b ≠ c) (P : TokenPath (host A b c e) (old a) (sink n)) :
    TokenShortcutFree P :=
  shortcut_of_local_uniqueness
    ⟨P.vertex,P.first,P.last,P.step,fun _ => trivial⟩ P.vertex.injective (host_local_unique hb)

#print axioms host_shortcut_free
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
