import Curvature.Einstein.Inversion
import Curvature.Einstein.Calculus

/-!
# Smooth coefficient functions and their chosen extensions

Definition 27.6 (`st:einstein-a:setting`). A cutoff is part of the
extension data. Multiplication by it is smooth wherever the original
coefficient is defined and vanishes on a neighbourhood of every point
outside its support. The construction applies to vector-valued
coefficients as well as scalar entries.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outside its open domain the values of the representative A are arbitrary. -/
def Coefficient (K : Region) (A : Sym 4 → E) : Prop :=
  ∃ V : Set (Sym 4), IsOpen V ∧ K.carrier ⊆ V ∧ V ⊆ regular ∧ ContDiffOn ℝ ∞ A V

structure Cutoff (K : Region) (V : Set (Sym 4)) where
  χ : Sym 4 → ℝ
  smooth : ContDiff ℝ ∞ χ
  bounds : ∀ z, χ z ∈ Icc 0 1
  one : ∀ᶠ z in 𝓝ˢ K.carrier, χ z = 1
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ V

variable {K : Region} {V : Set (Sym 4)}

theorem exists_cutoff (hv : IsOpen V) (hs : K.carrier ⊆ V) : Nonempty (Cutoff K V) := by
  obtain ⟨χ,hχ,hb,ho,hc,ht,_⟩ := compact_cutoff K.compact hv hs
  exact ⟨χ,hχ,hb,ho,hc,ht⟩

namespace Cutoff
variable (c : Cutoff K V) (A : Sym 4 → E)

def extend (z : Sym 4) : E := c.χ z • A z

theorem support_extend : tsupport (c.extend A) ⊆ tsupport c.χ :=
  tsupport_smul_subset_left _ _

theorem compact_extend : HasCompactSupport (c.extend A) :=
  IsCompact.of_isClosed_subset c.compact (isClosed_tsupport _) (c.support_extend A)

theorem zero_off {z : Sym 4} (hz : z ∉ V) : c.extend A z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (c.support (c.support_extend A h))

theorem agrees : c.extend A =ᶠ[𝓝ˢ K.carrier] A := by
  filter_upwards [c.one] with z hz
  rw [extend,hz,one_smul]

theorem agrees_on : EqOn (c.extend A) A K.carrier := (c.agrees A).self_of_nhdsSet

theorem compose {X : Type*} {f : X → Sym 4} {D : Set X} (hf : MapsTo f D K.carrier) :
    EqOn (c.extend A ∘ f) (A ∘ f) D := fun _ hx => c.agrees_on A (hf hx)

theorem derivative_agrees (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (c.extend A)) (iteratedFDeriv ℝ m A) K.carrier := by
  intro z hz
  have he : c.extend A =ᶠ[𝓝 z] A := mem_nhdsSet_iff_forall.mp (c.agrees A) z hz
  have he' : c.extend A =ᶠ[𝓝[univ] z] A := he.filter_mono nhdsWithin_le_nhds
  simpa only [iteratedFDerivWithin_univ] using
    he'.iteratedFDerivWithin_eq (𝕜 := ℝ) he.eq_of_nhds m

theorem smooth_extend (hv : IsOpen V) (ha : ContDiffOn ℝ ∞ A V) :
    ContDiff ℝ ∞ (c.extend A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport c.χ
  · exact c.smooth.contDiffAt.smul (ha.contDiffAt (hv.mem_nhds (c.support hz)))
  · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport c.χ).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport fun h => hy (c.support_extend A h)

theorem derivative_support (m : ℕ) :
    tsupport (iteratedFDeriv ℝ m (c.extend A)) ⊆ tsupport c.χ :=
  (tsupport_iteratedFDeriv_subset m).trans (c.support_extend A)

theorem derivative_max (hv : IsOpen V) (ha : ContDiffOn ℝ ∞ A V) (m : ℕ) :
    ∃ z ∈ tsupport c.χ, ∀ w,
      ‖iteratedFDeriv ℝ m (c.extend A) w‖ ≤ ‖iteratedFDeriv ℝ m (c.extend A) z‖ := by
  obtain ⟨x,hx⟩ := K.nonempty
  have hn : (tsupport c.χ).Nonempty :=
    ⟨x,subset_tsupport _ (show c.χ x ≠ 0 from (c.one.self_of_nhdsSet x hx).symm ▸ one_ne_zero)⟩
  have hc := (c.smooth_extend A hv ha).continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  obtain ⟨z,hz,he⟩ := IsCompact.exists_isMaxOn c.compact hn hc.norm.continuousOn
  refine ⟨z,hz,fun w => ?_⟩
  by_cases hw : w ∈ tsupport c.χ
  · exact he hw
  · rw [image_eq_zero_of_notMem_tsupport
      (show w ∉ tsupport (iteratedFDeriv ℝ m (c.extend A)) from
        fun h => hw (c.derivative_support A m h)),norm_zero]
    exact norm_nonneg _

theorem derivative_bound (hv : IsOpen V) (ha : ContDiffOn ℝ ∞ A V) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ m (c.extend A) z‖ ≤ C := by
  obtain ⟨z,_,hz⟩ := c.derivative_max A hv ha m
  exact ⟨_,norm_nonneg _,hz⟩

end Cutoff

theorem Coefficient.extension {A : Sym 4 → E} (h : K.Coefficient A) :
    ∃ (V : Set (Sym 4)) (c : Cutoff K V), IsOpen V ∧ K.carrier ⊆ V ∧ V ⊆ regular ∧
      ContDiffOn ℝ ∞ A V ∧ ContDiff ℝ ∞ (c.extend A) ∧ HasCompactSupport (c.extend A) ∧
      (c.extend A =ᶠ[𝓝ˢ K.carrier] A) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ m (c.extend A) z‖ ≤ C) := by
  obtain ⟨V,hv,hk,hr,ha⟩ := h
  obtain ⟨c⟩ := exists_cutoff hv hk
  exact ⟨V,c,hv,hk,hr,ha,c.smooth_extend A hv ha,c.compact_extend A,
    c.agrees A,c.derivative_bound A hv ha⟩

namespace Coefficient

theorem of_admissible {A : Sym 4 → E} (h : ContDiffOn ℝ ∞ A admissible) :
    K.Coefficient A := ⟨admissible,isOpen_admissible,K.subset,admissible_regular,h⟩

theorem of_regular {A : Sym 4 → E} (h : ContDiffOn ℝ ∞ A regular) :
    K.Coefficient A :=
  ⟨regular,isOpen_regular,K.subset.trans admissible_regular,Subset.rfl,h⟩

theorem inverse (K : Region) : K.Coefficient (fun z => z.val⁻¹) :=
  of_regular inverse_smooth

theorem inverse_entry (K : Region) (i j : Fin 4) :
    K.Coefficient (fun z => z.val⁻¹ i j) :=
  of_regular (inverse_entry_smooth i j)

theorem spatial_inverse (K : Region) :
    K.Coefficient (fun z => (spatial z.val⁻¹)⁻¹) :=
  of_admissible spatial_inverse_smooth

theorem spatial_inverse_entry (K : Region) (i j : Fin 3) :
    K.Coefficient (fun z => (spatial z.val⁻¹)⁻¹ i j) :=
  of_admissible (spatial_inverse_entry_smooth i j)

theorem time_reciprocal (K : Region) :
    K.Coefficient (fun z => (z.val⁻¹ 0 0)⁻¹) :=
  of_admissible time_reciprocal_smooth

/-- All the factors can be restricted to one open domain, including for
an empty product. The common domain can itself be chosen admissible. -/
theorem common_domain {ι : Type*} (S : Finset ι) {A : ι → Sym 4 → E}
    (h : ∀ i ∈ S, K.Coefficient (A i)) :
    ∃ V, IsOpen V ∧ K.carrier ⊆ V ∧ V ⊆ admissible ∧ ∀ i ∈ S, ContDiffOn ℝ ∞ (A i) V := by
  unfold Coefficient at h
  choose! W ho hk _hr hs using h
  refine ⟨admissible ∩ ⋂ i ∈ S, W i,isOpen_admissible.inter (isOpen_biInter_finset ho),
    fun _ hz => ⟨K.subset hz,mem_iInter₂.mpr fun i hi => hk i hi hz⟩,inter_subset_left,?_⟩
  exact fun i hi => (hs i hi).mono (fun _ hz => mem_iInter₂.mp hz.2 i hi)

theorem prod {ι : Type*} (S : Finset ι) {A : ι → Sym 4 → ℝ}
    (h : ∀ i ∈ S, K.Coefficient (A i)) :
    K.Coefficient (fun z => ∏ i ∈ S, A i z) := by
  obtain ⟨V,hv,hk,ha,hs⟩ := common_domain S h
  exact ⟨V,hv,hk,ha.trans admissible_regular,contDiffOn_prod hs⟩

end Coefficient
end Curvature.Einstein.Region
