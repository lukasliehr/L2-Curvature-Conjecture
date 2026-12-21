import Curvature.Green.Capacity.Cube.Basic
import Curvature.Measure.Affine

/-!
# The coordinate replacements in a cubical integral

For `st:harnack:poincare`, telescope from x to y. While taking
the derivative in slot i, exchange the earlier coordinate pairs
and exchange the i-th coordinate of x with the line parameter.
This is a linear involution of the product box, so the resulting
integral is again the one on the original cube.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity.Cube

open Harmonic (X)
open Sobolev (axis)

abbrev Triples := (X × X) × ℝ

def path (k : ℕ) (z : X × X) : X :=
  WithLp.toLp 2 fun j => if j.val < k then z.2 j else z.1 j

theorem path_start (z : X × X) : path 0 z = z.1 := by ext; simp [path]
theorem path_finish (z : X × X) : path 3 z = z.2 := by ext; simp [path]

def line (i : Fin 3) (z : X × X) (t : ℝ) : X :=
  WithLp.toLp 2 fun j => if j = i then t else path i.val z j

theorem line_left (i : Fin 3) (z : X × X) : line i z (z.1 i) = path i.val z := by
  ext j
  by_cases h : j = i <;> simp [line,h,path]

theorem line_right (i : Fin 3) (z : X × X) : line i z (z.2 i) = path (i.val+1) z := by
  ext j
  by_cases h : j = i
  · simp [line,path,h]
  · have he : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [line,path,WithLp.ofLp_toLp,h,if_false,he]

theorem line_derivative (i : Fin 3) (z : X × X) (t : ℝ) :
    HasDerivAt (line i z) (axis i) t := by
  have he : line i z = fun s => line i z 0 + s • axis i := by
    funext s
    apply PiLp.ext
    intro j
    by_cases h : j = i
    · simp [line,h,axis]
    · simp [line,h,axis]
  rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axis i)).const_add (line i z 0)

def swap (i : Fin 3) (z : Triples) : Triples :=
  ((line i z.1 z.2,path i.val z.1.swap),z.1.1 i)

theorem swap_twice (i : Fin 3) : Function.Involutive (swap i) := by
  intro z
  refine Prod.ext (Prod.ext (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)) ?_
  · by_cases h : j = i
    · simp [swap,line,path,h]
    · by_cases hl : j < i <;> simp [swap,line,path,h,hl]
  · by_cases h : j < i
    · have he : j ≠ i := ne_of_lt h
      simp [swap,line,path,h,he]
    · simp [swap,line,path,h]
  · simp [swap,line]

def permutation (i : Fin 3) : Triples ≃ₗ[ℝ] Triples where
  toFun := swap i
  invFun := swap i
  left_inv := swap_twice i
  right_inv := swap_twice i
  map_add' x y := by
    refine Prod.ext (Prod.ext (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)) ?_
    all_goals simp only [swap,line,path,WithLp.ofLp_toLp,Prod.fst_add,Prod.snd_add,
      Prod.fst_swap,Prod.snd_swap,PiLp.add_apply]
    all_goals split_ifs <;> rfl
  map_smul' c x := by
    refine Prod.ext (Prod.ext (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)) ?_
    all_goals simp only [swap,line,path,WithLp.ofLp_toLp,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_swap,Prod.snd_swap,PiLp.smul_apply,RingHom.id_apply]
    all_goals split_ifs <;> rfl

theorem swap_volume (i : Fin 3) : MeasurePreserving (swap i) volume volume := by
  let L := (permutation i).toLinearMap
  have hh : L.comp L = LinearMap.id := LinearMap.ext (swap_twice i)
  have he : |L.det| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,sq,← LinearMap.det_comp,hh,LinearMap.det_id,one_pow]
  refine ⟨L.continuous_of_finiteDimensional.measurable,?_⟩
  letI : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Triples).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := affine_pushforward (volume : Measure Triples) (permutation i) 0
  change Measure.map (fun x => L x + (0:Triples)) volume = ENNReal.ofReal |L.det|⁻¹ • volume at h
  simp only [add_zero,he,inv_one,ENNReal.ofReal_one,one_smul] at h
  exact h

variable (Q : Cube)

def productSet (i : Fin 3) := (Q.closed ×ˢ Q.closed) ×ˢ Q.interval i
def productVolume (i : Fin 3) := (Q.μ.prod Q.μ).prod (Q.ν i)

theorem path_mem {z : X × X} (hz : z ∈ Q.closed ×ˢ Q.closed) (k : ℕ) :
    path k z ∈ Q.closed := by
  intro j
  by_cases h : j.val < k
  · simpa only [path,WithLp.ofLp_toLp,if_pos h] using hz.2 j
  · simpa only [path,WithLp.ofLp_toLp,if_neg h] using hz.1 j

theorem line_mem {z : X × X} (hz : z ∈ Q.closed ×ˢ Q.closed) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Q.interval i) : line i z t ∈ Q.closed := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [line,WithLp.ofLp_toLp,if_true] using! ht
  · simpa only [line,WithLp.ofLp_toLp,if_neg h] using Q.path_mem hz i.val j

theorem swap_mem (i : Fin 3) {z : Triples} (hz : z ∈ Q.productSet i) :
    swap i z ∈ Q.productSet i :=
  ⟨⟨Q.line_mem hz.1 i hz.2,Q.path_mem (z := z.1.swap) ⟨hz.1.2,hz.1.1⟩ _⟩,hz.1.1 i⟩

theorem product_compact (i : Fin 3) : IsCompact (Q.productSet i) :=
  (Q.compact.prod Q.compact).prod isCompact_Icc

theorem product_volume (i : Fin 3) :
    Q.productVolume i = volume.restrict (Q.productSet i) := by
  rw [productVolume,μ,ν,Measure.prod_restrict,Measure.prod_restrict]
  rfl

theorem preserving (i : Fin 3) :
    MeasurePreserving (swap i) (Q.productVolume i) (Q.productVolume i) := by
  have he : swap i ⁻¹' Q.productSet i = Q.productSet i := by
    ext x
    exact ⟨fun h => swap_twice i x ▸ Q.swap_mem i h,fun h => Q.swap_mem i h⟩
  have hh := (swap_volume i).restrict_preimage (Q.product_compact i).measurableSet
  rwa [he,← Q.product_volume i] at hh

theorem permute (i : Fin 3) (f : X → ℝ) :
    (∫ z, f (line i z.1 z.2) ∂Q.productVolume i) =
      ∫ z, f z.1.1 ∂Q.productVolume i := by
  have hm : MeasurableEmbedding (swap i) :=
    (permutation i).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  exact (Q.preserving i).integral_comp hm (fun z => f z.1.1)

end Curvature.Green.Capacity.Cube
