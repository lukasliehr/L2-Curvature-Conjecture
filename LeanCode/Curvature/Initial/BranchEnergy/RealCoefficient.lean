import Curvature.Initial.BranchEnergy.Real

/-!
# Smallness tests on real coefficient fields
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (size)
open Horizontal.FourierDerivative (part)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

variable {r σ : ℝ} {K dK : Matrix}

def realLength (K : Matrix) (s : ℝ) (y : Plane) :=
  squareSum fun ij : Fin 2 × Fin 2 => K ij.1 ij.2 s y

def realGradientSize (K : Matrix) (s : ℝ) : ℝ≥0∞ :=
  (∑ ijk : Fin 2 × Fin 2 × Fin 2,
    size (1/2) (embed (spatial ijk.2.2 (K ijk.1 ijk.2.1 s))) ^ 2) ^ (1/2:ℝ)

def coefficientSize (r : ℝ) (K dK : Matrix) : ℝ≥0∞ :=
  ⨆ t ∈ I r, eLpNorm (realLength K t) ⊤ volume + realGradientSize K t +
    eLpNorm (realLength dK t) 4 volume

theorem length_lift (K : Matrix) (s : ℝ) : matrixLength (matrix K) s = realLength K s := by
  funext y
  simp only [matrixLength,matrix,vector,lift,embed,realLength,squareSum,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem sigma_eq (hs : ∀ i j, Smooth r (K i j)) (dK : Matrix) :
    sigma r (matrix K) (matrix dK) = coefficientSize r K dK := by
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  have he : gradientSize (matrix K) t = realGradientSize K t := by
    simp only [gradientSize,realGradientSize,matrix,vector,lift,fun i j k => part_embed k (hs i j t ht)]
  rw [length_lift,length_lift,he]

theorem embed_norm (f : Slice) (p : ℝ≥0∞) :
    eLpNorm (embed f) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_real _)

theorem of_entries (hn : 0 ≤ σ) (hs : ∀ i j, Smooth r (K i j))
    (hm : ∀ i j, Smooth r (dK i j)) (hd : ∀ i j, TimeJet r (K i j) (dK i j))
    (hb : ∀ i j t, t ∈ I r → eLpNorm (K i j t) ⊤ volume ≤ ENNReal.ofReal σ)
    (hg : ∀ i j k t, t ∈ I r →
      size (1/2) (embed (spatial k (K i j t))) ≤ ENNReal.ofReal σ)
    (hv : ∀ i j t, t ∈ I r → eLpNorm (dK i j t) 4 volume ≤ ENNReal.ofReal σ) :
    Coefficients r (matrix K) (matrix dK) σ := by
  refine ⟨hn,fun i j => (hs i j).lifted,fun i j t ht =>
    ((hm i j).lifted t ht).continuous.aestronglyMeasurable,fun i j => (hd i j).lifted,
    fun i j t ht => ?_,fun i j k t ht => ?_,fun i j t ht => ?_⟩
  · exact (embed_norm (K i j t) ⊤).trans_le (hb i j t ht)
  · change size (1/2) (part k (embed (K i j t))) ≤ _
    rw [part_embed _ (hs i j t ht)]
    exact hg i j k t ht
  exact (embed_norm (dK i j t) 4).trans_le (hv i j t ht)

theorem of_coefficientSize (hn : 0 ≤ σ) (hs : ∀ i j, Smooth r (K i j))
    (hm : ∀ i j, Smooth r (dK i j)) (hd : ∀ i j, TimeJet r (K i j) (dK i j))
    (hb : coefficientSize r K dK ≤ ENNReal.ofReal σ) :
    Coefficients r (matrix K) (matrix dK) σ :=
  Coefficients.of_sigma hn (fun i j => (hs i j).lifted)
    (fun i j t ht => ((hm i j).lifted t ht).continuous.aestronglyMeasurable)
    (fun i j => (hd i j).lifted) ((sigma_eq hs dK).trans_le hb)

end Curvature.Initial.BranchEnergy
