import Curvature.Optical.Hodge.Analysis.Heat

/-!
# Geometric Littlewood–Paley norms

Definition 76.1 (`st:hodge:setting`), part (8). P⁰ uses Borel
representatives and unweighted mixed norms. B⁰ retains a specified
area L² input at every time, including the two endpoints. The
initial Besov norm uses a single area L² vector.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Comparison
open Sharp (X)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)

variable (p : Profiles) {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {H : Setting s E M} (C : Comparison H) {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

local notation "Field" => Time s × X → Components 𝕜 r

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

structure Mixed (u : Field) : Prop where
  borel : StronglyMeasurable u
  good : ∀ᵐ t ∂intervalMeasure s, admissible H u t
  blocks : ∀ j, StronglyMeasurable[completed s] (C.output p u j)

structure AllTimes (u : Field) : Prop where
  joint : AEStronglyMeasurable u ((intervalMeasure s).prod volume)
  good : ∀ t, admissible H u t
  blocks : ∀ j, StronglyMeasurable[completed s] (C.output p u j)

open scoped Classical in
def P0 (u : Field) : ℝ≥0∞ :=
  if C.Mixed p u then ∑' j, eLpNorm (C.output p u j) 2 (intervalMeasure s) else ⊤

open scoped Classical in
def B0 (u : Field) : ℝ≥0∞ :=
  if C.AllTimes p u then ∑' j, ⨆ t : Time s, C.areaNorm t (C.output p u j t) else ⊤

def cap (u : H.H0 0 𝕜 r) : ℝ≥0∞ :=
  let t : Time s := ⟨0,H.initial⟩
  let v : Lp (Components 𝕜 r) 2 (C.leaf t).P.μ := by rw [C.measure]; exact u
  ∑' j, C.areaNorm t (C.block p t j (C.read t v))

theorem P0_eq {u : Field} (h : C.Mixed p u) :
    C.P0 p u = eLpNorm (C.output p u 0) 2 (intervalMeasure s) +
      ∑' j, eLpNorm (C.output p u (j+1)) 2 (intervalMeasure s) := by
  rw [P0,if_pos h,tsum_eq_zero_add' ENNReal.summable]

theorem B0_eq {u : Field} (h : C.AllTimes p u) :
    C.B0 p u = (⨆ t : Time s, C.areaNorm t (C.output p u 0 t)) +
      ∑' j, ⨆ t : Time s, C.areaNorm t (C.output p u (j+1) t) := by
  rw [B0,if_pos h,tsum_eq_zero_add' ENNReal.summable]

theorem cap_eq (u : H.H0 0 𝕜 r) :
    let t : Time s := ⟨0,H.initial⟩
    let v : Lp (Components 𝕜 r) 2 (C.leaf t).P.μ := by rw [C.measure]; exact u
    C.cap p u = C.areaNorm t (C.block p t 0 (C.read t v)) +
      ∑' j, C.areaNorm t (C.block p t (j+1) (C.read t v)) := by
  intro t v
  exact tsum_eq_zero_add' ENNReal.summable

theorem sample_congr {u v : Field} (h : u =ᵐ[(intervalMeasure s).prod volume] v) :
    ∀ᵐ t ∂intervalMeasure s, C.sample t u = C.sample t v := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  have he : (fun x => u (t,x)) =ᵐ[(C.leaf t).P.μ] fun x => v (t,x) :=
    (C.leaf t).P.ae_iff.mpr ht
  rw [sample,sample]
  apply congrArg
  by_cases hu : MemLp (fun x => u (t,x)) 2 (C.leaf t).P.μ
  · exact Fourier.ProductL2.slice_of_ae (he.trans (Fourier.ProductL2.coe_slice
      (hu.ae_eq he)).symm)
  rw [Fourier.ProductL2.slice_zero hu,
    Fourier.ProductL2.slice_zero (mt (memLp_congr_ae he).mpr hu)]

theorem mixed_independent {u v : Field} (hu : C.Mixed p u) (hv : C.Mixed p v)
    (he : u =ᵐ[((intervalMeasure s).prod volume).completion] v) : C.P0 p u = C.P0 p v := by
  rw [P0,P0,if_pos hu,if_pos hv]
  exact tsum_congr fun j => eLpNorm_congr_ae
    ((C.sample_congr (u := u) (v := v) he).mono fun t ht => congrArg (C.block p t j) ht)

end Curvature.Optical.Hodge.Comparison
