import Curvature.Aggregation.SpectralSum.Symbols
import Curvature.Optical.Buffer.Angular.NormalGradient
import Curvature.Optical.PhaseSlab.Coefficients

/-!
# Spatial gradients of the symbols and their norms on the faces

For Definition `st:fd147-1:operators`. In an adapted frame `|∇f|² = ∑_k (E_kf)²` and
`|∇N|² = ∑_{i,k} g(∇_{E_i}N,E_k)²`, and these lengths are continuous up to both caps. On each face
the squared norm is the integral in `dt` of the squared section norm, hence by `S ≤ 1` the section
bounds of the physical datum give `‖∇b‖_own + ‖∇N‖_own ≤ C_phys η` and
`‖f_r‖_∞ + ‖∇f_r‖_own ≤ C_phys e_r`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (SliceFrame function_contDiff vector_of_contDiff)
open Optical.PhaseSlab (covE smooth_coefficient)
open SpectralSum (SmoothAmp closedSlab spaceD)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space}

/-- The slice gradient is dual to the spatial differential. -/
theorem slope_pair (hx : x.1 ∈ Icc 0 S) (f : ℝ × Space → ℝ) (v : Space) :
    X.datum.slab.slice x (X.datum.slab.grad x f) v = spaceD f x v :=
  (X.datum.slab.grad_pair (p := x) hx f v).trans
    (congrArg (fun L : Space →L[ℝ] ℝ => L v) mfderiv_eq_fderiv)

/-- A smooth spatial vector field on the closed slab. -/
theorem spatial_field {Y : ℝ × Space → Space} (hY : ContDiffOn ℝ ∞ Y (closedSlab S)) :
    SmoothVector X.time fun q => ((0:ℝ),Y q) :=
  vector_of_contDiff (contDiffOn_const.prodMk hY)

/-- The coefficients `g(∇_ZY,W)` of smooth spatial fields are smooth up to both caps. -/
theorem coefficient_smooth {Y Z W : ℝ × Space → Space} (hY : ContDiffOn ℝ ∞ Y (closedSlab S))
    (hZ : ContDiffOn ℝ ∞ Z (closedSlab S)) (hW : ContDiffOn ℝ ∞ W (closedSlab S)) :
    ContDiffOn ℝ ∞ (fun q => X.datum.slab.slice q (covE X.datum.slab q Y ((0:ℝ),Z q)) (W q))
      (closedSlab S) := by
  refine (function_contDiff (smooth_coefficient (D := X.datum.slab) (X.spatial_field hY)
    (X.spatial_field hZ) (X.spatial_field hW))).congr fun q _ => ?_
  rw [Optical.PhaseSlab.metric_slice,mul_zero,zero_add]
  rfl

section Frame

variable (F : SliceFrame X.datum.slab)

/-- `|∇f|² = ∑_k (E_kf)²`. -/
theorem gradLength_frame (hx : x.1 ∈ Icc 0 S) (f : ℝ × Space → ℝ) :
    X.opticalSlab.gradLength f x ^ 2 = ∑ k, spaceD f x (F.E k x) ^ 2 := by
  obtain ⟨e,he,ho⟩ := F.exists_basis_at hx
  have h1 : X.opticalSlab.gradLength f x ^ 2 =
      X.datum.slab.slice x (X.datum.slab.grad x f) (X.datum.slab.grad x f) :=
    Real.sq_sqrt (Optical.PhaseSlab.slice_nonneg (D := X.datum.slab) hx _)
  rw [h1]
  refine (ho.squared _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [← ho.coord _ k,he]
  exact congrArg (· ^ 2) (X.slope_pair hx f _)

/-- `|∇N|² = ∑_{i,k} g(∇_{E_i}N,E_k)²`. -/
theorem normalGrad_frame (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    Optical.PhaseSlab.size X.datum.slab x (two (X.normalGrad x θ)) ^ 2 =
      ∑ i, ∑ k, X.datum.slab.slice x (covE X.datum.slab x (fun q => X.N q θ)
        ((0:ℝ),F.E i x)) (F.E k x) ^ 2 := by
  obtain ⟨e,he,ho⟩ := F.exists_basis_at hx
  obtain ⟨b,h0,hs,hb⟩ := Optical.PhaseSlab.adapted_frame X.datum.slab hx ho
  let G := X.normalGrad x θ
  have hG (Y Z : ℝ × Space) : G Y Z = X.datum.slab.slice x (covE X.datum.slab x
      (fun q => X.N q θ) ((0:ℝ),Y.2)) Z.2 := rfl
  have hl (Z : ℝ × Space) : G (b 0) Z = 0 := by
    rw [hG,h0]
    change X.datum.slab.slice x (covE X.datum.slab x (fun q => X.N q θ) 0) Z.2 = 0
    rw [map_zero,map_zero]
    rfl
  have hr (Z : ℝ × Space) : G Z (b 0) = 0 := by
    rw [hG,h0]
    exact map_zero _
  have h1 : Optical.PhaseSlab.size X.datum.slab x (two G) ^ 2 =
      ∑ q : Fin 4 × Fin 4, G (b q.1) (b q.2) ^ 2 := by
    rw [Optical.PhaseSlab.size_sq X.datum.slab hx hb]
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ fun I => ?_
    exact (congrArg (· ^ 2) (Real.norm_eq_abs _)).trans (sq_abs _)
  change Optical.PhaseSlab.size X.datum.slab x (two G) ^ 2 = _
  rw [h1,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [hl,zero_pow two_ne_zero,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,hr,zero_pow two_ne_zero,zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hG,hs,hs,he,he]

end Frame

/-- The length of the slice gradient of a smooth function is continuous up to both caps. -/
theorem gradLength_continuous {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (closedSlab S)) :
    ContinuousOn (X.opticalSlab.gradLength f) (closedSlab S) := by
  let F := AssembledError.sliceFrame X.datum.slab
  have h1 (k : Fin 3) : ContinuousOn (fun x => spaceD f x (F.E k x)) (closedSlab S) := by
    have h2 := ((SmoothAmp.of_space hf).spaceD X.datum.pos).apply
      (.of_space (X.frame_contDiff F k))
    exact (h2.at_angle ⟨EuclideanSpace.single 0 1,by simp⟩).continuousOn
  refine ((continuousOn_finsetSum Finset.univ fun k _ => (h1 k).pow 2).sqrt).congr fun x hx => ?_
  change _ = √(∑ k, spaceD f x (F.E k x) ^ 2)
  rw [← X.gradLength_frame F hx.1 f]
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm

/-- The length of `∇N` is continuous up to both caps. -/
theorem normalGrad_continuous (θ : Sphere) : ContinuousOn
    (fun x => Optical.PhaseSlab.size X.datum.slab x (two (X.normalGrad x θ))) (closedSlab S) := by
  let F := AssembledError.sliceFrame X.datum.slab
  have hN := X.normal_smooth.at_angle θ
  refine ((continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ
    fun k _ => (X.coefficient_smooth hN (X.frame_contDiff F i)
      (X.frame_contDiff F k)).continuousOn.pow 2).sqrt).congr fun x hx => ?_
  change _ = √(∑ i, ∑ k, X.datum.slab.slice x (covE X.datum.slab x (fun q => X.N q θ)
    ((0:ℝ),F.E i x)) (F.E k x) ^ 2)
  rw [← X.normalGrad_frame F hx.1 θ]
  exact (Real.sqrt_sq (Optical.PhaseSlab.size_nonneg _ _)).symm

/-- On every face the squared norm is the integral in time of the squared section norm. -/
theorem ownNorm_le_section {f : ℝ × Space → Sphere → ℝ}
    (hf : ∀ θ, ContinuousOn (fun x => f x θ) (closedSlab S)) :
    X.ownNorm (fun x θ => ‖f x θ‖ₑ) ≤ X.secNorm (fun x θ => ‖f x θ‖ₑ) :=
  iSup_mono fun θ => Optical.PhaseSlab.OpticalSlab.ownNorm_le_secNorm X.datum.le_one two_ne_zero
    ENNReal.ofNat_ne_top (continuousOn_iff_continuous_restrict.mp (hf θ)).measurable.enorm

variable {X}

/-- The own-face form of the bounds in field (2) of the physical datum. -/
theorem SymbolBounds.own {B : ℝ} (h : X.SymbolBounds B) :
    X.ownNorm (fun x θ => ‖X.opticalSlab.gradLength (fun q => X.b q θ) x‖ₑ) +
      X.ownNorm (fun x θ => ‖Optical.PhaseSlab.size X.datum.slab x (two (X.normalGrad x θ))‖ₑ) ≤
        ENNReal.ofReal (B * η) ∧
    ∀ r : ℕ, X.supNorm (fun x θ => ‖X.f r x θ‖ₑ) +
      X.ownNorm (fun x θ => ‖X.opticalSlab.gradLength (fun q => X.f r q θ) x‖ₑ) ≤
        ENNReal.ofReal (B * X.e r) :=
  ⟨(add_le_add (X.ownNorm_le_section fun θ => X.gradLength_continuous (X.lapse_smooth.at_angle θ))
      (X.ownNorm_le_section X.normalGrad_continuous)).trans h.gradients,
    fun r => (add_le_add le_rfl (X.ownNorm_le_section fun θ =>
      X.gradLength_continuous ((X.f_smooth r).at_angle θ))).trans (h.weight r)⟩

end Curvature.Aggregation.SignedPrefix
