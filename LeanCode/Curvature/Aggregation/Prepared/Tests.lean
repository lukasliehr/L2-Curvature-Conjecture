import Curvature.Optical.Buffer.AngularCap

/-!
# The numbers of the angular tests

Definition `st:angular:choices`, the thresholds and bounds of the angular requirements. For one list
of lapse powers they consist of the upper diameter `d_in`, the thresholds `η_ang`, `h_*`,
`c_{*,ang}` and the bounds of the shear, heat, symbol, fixed-time and ray estimates. Another list
has its own numbers. For both lists one takes the minima of the thresholds and the maxima of the
bounds.
-/

open Set
noncomputable section

namespace Curvature.Aggregation

open Optical.Buffer (CapChoices)

/-- The list `𝓕 = {-3,-2,-1,0,1,2,3}` of lapse powers. -/
def lapseList : Finset ℝ := {-3,-2,-1,0,1,2,3}

theorem mem_lapseList {a : ℝ} : a ∈ lapseList ↔ ∃ n : ℤ, n ∈ Icc (-3) 3 ∧ (n : ℝ) = a := by
  simp only [lapseList,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨-3,by simp⟩,⟨-2,by simp⟩,⟨-1,by simp⟩,⟨0,by simp⟩,⟨1,by simp⟩,⟨2,by simp⟩,⟨3,by simp⟩]
  · rintro ⟨n,⟨h1,h2⟩,rfl⟩
    interval_cases n <;> simp

/-- The powers `V ∪ (V - 1)` of the ray estimates for a list `V`. -/
def rayPowers (V : Finset ℝ) : Finset ℝ := V ∪ V.image (· - 1)

/-- For the list `𝓕` the ray powers are `-4,…,3`. -/
theorem mem_rayPowers {a : ℝ} :
    a ∈ rayPowers lapseList ↔ ∃ n : ℤ, n ∈ Icc (-4) 3 ∧ (n : ℝ) = a := by
  simp only [rayPowers,Finset.mem_union,Finset.mem_image,mem_lapseList]
  constructor
  · rintro (⟨n,⟨h1,h2⟩,rfl⟩ | ⟨_,⟨n,⟨h1,h2⟩,rfl⟩,rfl⟩)
    · exact ⟨n,⟨by omega,h2⟩,rfl⟩
    · exact ⟨n-1,⟨by omega,by omega⟩,by push_cast; ring⟩
  · rintro ⟨n,⟨h1,h2⟩,rfl⟩
    rcases h1.lt_or_eq with h | rfl
    · exact .inl ⟨n,⟨by omega,h2⟩,rfl⟩
    · exact .inr ⟨-3,⟨-3,by simp,by norm_num⟩,by norm_num⟩

/-- The numbers of the angular tests for one list of powers which contains `0` and `-1`. The upper
diameter is `d_in`, the thresholds are `η_ang`, `h_*`, `c_{*,ang}`. The bounds are the constants of
the localized shear, of the cutoff torsion estimate `C_half`, of the symbols, of the weights with
the power `a`, of the fixed-time estimates with the base `B₀` and of the ray estimates with the
bases `C₁`, `K_ray`. -/
structure AngularTests where
  powers : Finset ℝ
  zero_mem : (0:ℝ) ∈ powers
  neg_one_mem : (-1:ℝ) ∈ powers
  dIn : ℝ
  dIn_mem : dIn ∈ Ioc (0:ℝ) (1/4)
  η : ℝ
  η_pos : 0 < η
  h : ℝ
  h_pos : 0 < h
  c : ℝ
  c_pos : 0 < c
  shear : ℝ
  shear_pos : 0 < shear
  half : ℝ
  one_le_half : 1 ≤ half
  sym : ℝ
  sym_pos : 0 < sym
  weight : ℝ → ℝ
  weight_pos : ∀ a ∈ powers, 0 < weight a
  fixed : ℝ
  fixed_pos : 0 < fixed
  B₀ : ℝ
  one_le_B₀ : 1 ≤ B₀
  ray : ℝ
  ray_pos : 0 < ray
  C₁ : ℝ
  one_le_C₁ : 1 ≤ C₁
  Kr : ℝ
  one_le_Kr : 1 ≤ Kr

namespace AngularTests

variable (T T' : AngularTests)

/-- The choices of the angular record of `st:fd115-2:notation` for the list of `T`, the separation
threshold `r_*` and the upper diameter `d_in`. -/
def capChoices {r : ℝ} (hr : 1 ≤ r) : CapChoices where
  powers := T.powers
  zero_mem := T.zero_mem
  neg_one_mem := T.neg_one_mem
  r := r
  one_le_r := hr
  d₀ := T.dIn
  d₀_mem := T.dIn_mem

/-- The thresholds of `T'` are at most the thresholds of `T`, and the bounds of `T'` are at least
the bounds of `T`. -/
structure Weaker : Prop where
  powers : T.powers ⊆ T'.powers
  thresholds : T'.dIn ≤ T.dIn ∧ T'.η ≤ T.η ∧ T'.h ≤ T.h ∧ T'.c ≤ T.c
  shear : T.shear ≤ T'.shear
  half : T.half ≤ T'.half
  sym : T.sym ≤ T'.sym
  weight : ∀ a, T.weight a ≤ T'.weight a
  fixed : T.fixed ≤ T'.fixed ∧ T.B₀ ≤ T'.B₀
  ray : T.ray ≤ T'.ray ∧ T.C₁ ≤ T'.C₁ ∧ T.Kr ≤ T'.Kr

/-- The minima of the thresholds and the maxima of the bounds, for the union of two lists with
separate numbers. -/
def common : AngularTests where
  powers := T.powers ∪ T'.powers
  zero_mem := Finset.mem_union_left _ T.zero_mem
  neg_one_mem := Finset.mem_union_left _ T.neg_one_mem
  dIn := min T.dIn T'.dIn
  dIn_mem := ⟨lt_min T.dIn_mem.1 T'.dIn_mem.1,(min_le_left _ _).trans T.dIn_mem.2⟩
  η := min T.η T'.η
  η_pos := lt_min T.η_pos T'.η_pos
  h := min T.h T'.h
  h_pos := lt_min T.h_pos T'.h_pos
  c := min T.c T'.c
  c_pos := lt_min T.c_pos T'.c_pos
  shear := max T.shear T'.shear
  shear_pos := lt_max_of_lt_left T.shear_pos
  half := max T.half T'.half
  one_le_half := le_max_of_le_left T.one_le_half
  sym := max T.sym T'.sym
  sym_pos := lt_max_of_lt_left T.sym_pos
  weight a := max (T.weight a) (T'.weight a)
  weight_pos a ha := (Finset.mem_union.mp ha).elim
    (fun h => lt_max_of_lt_left (T.weight_pos a h)) fun h => lt_max_of_lt_right (T'.weight_pos a h)
  fixed := max T.fixed T'.fixed
  fixed_pos := lt_max_of_lt_left T.fixed_pos
  B₀ := max T.B₀ T'.B₀
  one_le_B₀ := le_max_of_le_left T.one_le_B₀
  ray := max T.ray T'.ray
  ray_pos := lt_max_of_lt_left T.ray_pos
  C₁ := max T.C₁ T'.C₁
  one_le_C₁ := le_max_of_le_left T.one_le_C₁
  Kr := max T.Kr T'.Kr
  one_le_Kr := le_max_of_le_left T.one_le_Kr

theorem common_spec : T.Weaker (common T T') ∧ T'.Weaker (common T T') :=
  ⟨⟨Finset.subset_union_left,
      ⟨min_le_left _ _,min_le_left _ _,min_le_left _ _,min_le_left _ _⟩,le_max_left _ _,
      le_max_left _ _,le_max_left _ _,fun _ => le_max_left _ _,⟨le_max_left _ _,le_max_left _ _⟩,
      ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _⟩⟩,
    ⟨Finset.subset_union_right,
      ⟨min_le_right _ _,min_le_right _ _,min_le_right _ _,min_le_right _ _⟩,le_max_right _ _,
      le_max_right _ _,le_max_right _ _,fun _ => le_max_right _ _,
      ⟨le_max_right _ _,le_max_right _ _⟩,⟨le_max_right _ _,le_max_right _ _,le_max_right _ _⟩⟩⟩

/-- Numbers with prescribed bounds and a smaller threshold `c_{*,ang}` for the aperture. -/
def withAperture {c : ℝ} (hc : 0 < c) : AngularTests := { T with c := c, c_pos := hc }

end AngularTests
end Curvature.Aggregation
