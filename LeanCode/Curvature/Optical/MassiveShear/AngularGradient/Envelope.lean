import Curvature.Optical.AngularGeometry.CurvatureDual
import Curvature.Optical.MassiveShear.AngularGradient.Coefficient
import Curvature.Optical.MassiveShear.AngularGradient.Entries
import Curvature.Optical.MassiveShear.AngularGradient.Orientation
import Curvature.Optical.MassiveShear.Transverse

/-!
# The comparison function and the terms of order `-1/2`

For `st:fd116-2:angular-gradient`. The curvature components `ρ, ς, β`, the incoming derivative of
the shear and the product `|D_ωχ||κ|` are square integrable over the face, not on every section.
Their sum is the comparison function. On every section the one-form `Ξ` and the contraction of the
incoming derivative with the angular velocity are bounded at the order `-1/2`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open AngularGradient (Entry)
open Angular (Sphere Space planeAt)
open CutTrace (Weak Coefficient multiplierCost)
open Heat.Parameter (Time)
open PhaseSlab (chiHat joint_slab)
open Sharp (X)
open Transverse (Sized)

/-! ### The comparison function -/

section Envelope

variable {S : ℝ} (G : Geometry S) {θ : Sphere} (ϑ : planeAt θ) (p : ℝ × Space)

/-- The sum of the terms which are only square integrable over the face. -/
def Geometry.envelope : ℝ :=
  |G.phase.rho p θ| + |G.phase.sigma G.o p θ| +
    G.mag θ (fun p => AngularGeometry.one (G.phase.beta p θ)) p +
      G.mag θ (fun p => G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ)) p +
        G.mag θ (fun p => two (G.phase.dchi p θ (direction θ ϑ))) p *
          G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).kappa) p

theorem Geometry.envelope_parts :
    (|G.phase.rho p θ| ≤ |G.envelope ϑ p| ∧ |G.phase.sigma G.o p θ| ≤ |G.envelope ϑ p| ∧
      G.mag θ (fun p => AngularGeometry.one (G.phase.beta p θ)) p ≤ |G.envelope ϑ p|) ∧
    G.mag θ (fun p => G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ)) p ≤
      |G.envelope ϑ p| ∧
    G.mag θ (fun p => two (G.phase.dchi p θ (direction θ ϑ))) p *
      G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).kappa) p ≤ |G.envelope ϑ p| := by
  have hm {r : ℕ} (A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : 0 ≤ G.mag θ A p :=
    G.phase.size_nonneg _
  have h₁ := abs_nonneg (G.phase.rho p θ)
  have h₂ := abs_nonneg (G.phase.sigma G.o p θ)
  have h₃ := hm fun p => AngularGeometry.one (G.phase.beta p θ)
  have h₄ := hm fun p => G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ)
  have h₅ := mul_nonneg (hm fun p => two (G.phase.dchi p θ (direction θ ϑ)))
    (hm fun p => AngularGeometry.one (G.phase.jet p θ).kappa)
  have h₆ : 0 ≤ G.envelope ϑ p := by
    unfold Geometry.envelope
    linarith
  rw [abs_of_nonneg h₆]
  unfold Geometry.envelope
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> linarith

end Envelope

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- Smooth functions of the slab are continuous along the face, the caps included. -/
theorem scalar_continuousOn {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Curvature.Time.Domain.closedInterval G.pos) Space f) :
    ContinuousOn (f ∘ F.Φ) (ClosedData.cylinder 0 S X) :=
  (hf (chartAt Space (0 : Space)) (IsManifold.chart_mem_maximalAtlas 0)).continuousOn.comp
    F.Φ_continuousOn fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩

/-- The incoming derivative of the shear is a smooth screen tensor. -/
theorem _root_.Curvature.Optical.MassiveShear.Geometry.incoming_tensor (G : Geometry S)
    (θ : Sphere) : G.phase.ScreenTensor θ
      fun p => G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ) :=
  screen_tensor (ScreenField.DP (chiHat_screen G.phase) bar_joint) (mem_univ θ)

theorem _root_.Curvature.Optical.MassiveShear.Geometry.dchi_tensor (G : Geometry S)
    (ϑ : planeAt θ) :
    G.phase.ScreenTensor θ fun p => two (G.phase.dchi p θ (direction θ ϑ)) := by
  have h := dang_tensor (chi_screen G.phase) (mem_univ θ) (direction θ ϑ)
  simpa only [PositivePhase.dchi,PositivePhase.dang₂,two_untwo] using h

theorem envelope_continuousOn (ϑ : planeAt θ) :
    ContinuousOn (G.envelope ϑ ∘ F.Φ) (ClosedData.cylinder 0 S X) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ := (F.scalar_continuousOn (joint_slab (joint_rho (P := G.phase)) hθ)).abs
  have h₂ := (F.scalar_continuousOn (joint_slab (joint_sigma (P := G.phase) G.vacuum G.o) hθ)).abs
  have k₁ : G.phase.ScreenTensor θ fun p => AngularGeometry.one (G.phase.beta p θ) :=
    screen_tensor (beta_screen G.phase) hθ
  have k₂ : G.phase.ScreenTensor θ fun p => AngularGeometry.one (G.phase.jet p θ).kappa :=
    screen_tensor (kappa_screen G.phase) hθ
  have h₃ := F.mag_continuousOn k₁
  have h₄ := F.mag_continuousOn (G.incoming_tensor θ)
  have h₅ := F.mag_continuousOn (G.dchi_tensor ϑ)
  have h₆ := F.mag_continuousOn k₂
  refine ((((h₁.add h₂).add h₃).add h₄).add (h₅.mul h₆)).congr fun z _ => ?_
  rw [Function.comp_apply,Geometry.envelope]
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply]

end Face

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The comparison function on a cut is continuous. -/
theorem envelope_continuous (ϑ : planeAt θ) :
    Continuous fun y => D.envelope ϑ ((D.sheet v θ t).Φ y) :=
  RaySup.slice ((D.face v θ).envelope_continuousOn ϑ) t.property

/-! ### The curvature components on a cut -/

theorem negative_weak {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Curvature.Time.Domain.closedInterval D.pos) Space f)
    (hn : (D.face v θ).negative f ≤ ENNReal.ofReal (K*η)) :
    Weak (-(1/2)) (fun y => f ((D.sheet v θ t).Φ y)) (K*η) :=
  Weak.of_size D.size_mul.1 ((D.sheet v θ t).scalar_smooth hf).continuous
    ((le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Icc 0 S) => CutTrace.size (-(1/2)) fun y =>
      f ((D.face v θ).Φ (t,y))) t.val t.property).trans hn)

theorem negative_one {a : ℝ × Space → (ℝ × Space) →L[ℝ] ℝ}
    (ha : D.phase.ScreenTensor θ fun p => AngularGeometry.one (a p))
    (hn : (D.face v θ).negativeOne a ≤ ENNReal.ofReal (K*η)) (j : Fin 2) :
    Weak (-(1/2)) (fun y => a ((D.sheet v θ t).Φ y) ((D.sheet v θ t).E y j)) (K*η) := by
  refine Weak.of_size D.size_mul.1 ((D.sheet v θ t).entry_smooth ha ![j]).continuous ?_
  have e : (fun y => a ((D.sheet v θ t).Φ y) ((D.sheet v θ t).E y j)) =
      fun y => a ((D.face v θ).Φ (t.val,y)) ((D.face v θ).E (t.val,y) j) :=
    funext fun y => by rw [D.sheet_E,D.sheet_Φ]
  rw [e]
  refine (CutTrace.size_entry_le_listSize (-(1/2)) (fun i y =>
    a ((D.face v θ).Φ (t.val,y)) ((D.face v θ).E (t.val,y) i)) j).trans ?_
  exact (le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Icc 0 S) => CutTrace.listSize (-(1/2)) fun i y =>
    a ((D.face v θ).Φ (t,y)) ((D.face v θ).E (t,y) i)) t.val t.property).trans hn

variable (ϑ : planeAt θ)

theorem rho_entry : Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y))
    (fun y => D.phase.rho ((D.sheet v θ t).Φ y) θ) 1 (K*η) := by
  have h : (D.face v θ).curvatureTrace ≤ ENNReal.ofReal (K*η) := (D.bounds v θ).curvatureTrace
  rw [Face.curvatureTrace] at h
  exact .of_bulk (D.negative_weak v θ t (joint_slab joint_rho (mem_univ θ))
    ((le_self_add.trans (le_self_add.trans le_self_add)).trans h)) fun y =>
      (D.envelope_parts ϑ ((D.sheet v θ t).Φ y)).1.1

theorem sigma_entry : Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y))
    (fun y => D.phase.sigma D.o ((D.sheet v θ t).Φ y) θ) 1 (K*η) := by
  have h : (D.face v θ).curvatureTrace ≤ ENNReal.ofReal (K*η) := (D.bounds v θ).curvatureTrace
  rw [Face.curvatureTrace] at h
  exact .of_bulk (D.negative_weak v θ t (joint_slab (joint_sigma D.vacuum D.o) (mem_univ θ))
    ((le_add_self.trans (le_self_add.trans le_self_add)).trans h)) fun y =>
      (D.envelope_parts ϑ ((D.sheet v θ t).Φ y)).1.2.1

theorem beta_entry (i : Fin 2) : Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y))
    (fun y => D.phase.beta ((D.sheet v θ t).Φ y) θ ((D.sheet v θ t).E y i)) 1 (K*η) := by
  have h : (D.face v θ).curvatureTrace ≤ ENNReal.ofReal (K*η) := (D.bounds v θ).curvatureTrace
  rw [Face.curvatureTrace] at h
  exact .of_bulk (D.negative_one v θ t (screen_tensor (beta_screen D.phase) (mem_univ θ))
    ((le_add_self.trans le_self_add).trans h) i) fun y =>
      ((D.sheet v θ t).component_one y _ i).trans
        (D.envelope_parts ϑ ((D.sheet v θ t).Φ y)).1.2.2

theorem incoming_entry (i b : Fin 2) : Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y))
    (fun y => D.phase.DP θ (fun q => two (chiHat D.phase q θ)) ((D.sheet v θ t).Φ y)
      (D.phase.B ((D.sheet v θ t).Φ y) θ) ![(D.sheet v θ t).E y i,(D.sheet v θ t).E y b])
        1 (2 * (Face.incomingCost K * η)) := by
  have hw (y : X) : (fun k => (D.sheet v θ t).E y (![i,b] k)) =
      ![(D.sheet v θ t).E y i,(D.sheet v θ t).E y b] := by
    funext k
    fin_cases k <;> rfl
  have he (y : X) : (fun k => (D.face v θ).E (t.val,y) (![i,b] k)) =
      ![(D.sheet v θ t).E y i,(D.sheet v θ t).E y b] :=
    (funext fun k => (D.sheet_E v θ t y (![i,b] k)).symm).trans (hw y)
  refine .of_bulk (cast (congrArg (fun f => Weak (-(1/2)) f _) (funext fun y => ?_))
    (Face.shear_weak (D.bounds v θ) t.property ![i,b])) fun y => ?_
  · rw [Face.comp_apply,he y,D.sheet_Φ]
  · rw [← hw y]
    exact ((D.sheet v θ t).component_le y _ ![i,b]).trans
      (D.envelope_parts ϑ ((D.sheet v θ t).Φ y)).2.1

end Prepared

/-! ### Contractions with the angular velocity -/

/-- The value of a tensor on a frame vector and the angular velocity. -/
theorem Sheet.flip_expand {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)
    (ν : TangentSpace 𝓘(ℝ,X) θ) (y : X) (B : (ℝ × Space) [×2]→L[ℝ] ℝ) (i : Fin 2) :
    (untwo B).flip (G.phase.W (C.Φ y) θ ν) (C.E y i) =
      ∑ b, C.velocity ν b y * B ![C.E y i,C.E y b] := by
  rw [ContinuousLinearMap.flip_apply,C.velocity_expand ν y,map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul,smul_eq_mul,untwo_apply]

/-- The constant of the multiplication by a component of the angular velocity. -/
def turnCost (K : ℝ) : ℝ := multiplierCost (velocityCost K) + velocityCost K

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S) {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1)
include hϑ

/-- The contraction of the incoming derivative of the shear with the angular velocity. -/
theorem incoming_contracted (i : Fin 2) :
    Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) (fun y =>
      (untwo (D.phase.DP θ (fun q => two (chiHat D.phase q θ)) ((D.sheet v θ t).Φ y)
        (D.phase.B ((D.sheet v θ t).Φ y) θ))).flip
          (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ)) ((D.sheet v θ t).E y i))
      (2 * (velocityCost K * 1)) (2 * (turnCost K * (2 * (Face.incomingCost K * η)))) := by
  simp only [(D.sheet v θ t).flip_expand]
  exact .sum₂ fun b => (D.incoming_entry v θ t ϑ i b).coeff (D.velocity_coefficient v θ t hϑ b)

/-- The one-form `Ξ`. -/
theorem curvatureXi_bound (i : Fin 2) :
    Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) (fun y =>
      D.curvatureXi ((D.sheet v θ t).Φ y) θ (direction θ ϑ) ((D.sheet v θ t).E y i))
      (|(3/2 : ℝ)| * (velocityCost K * 1 + 2 * (velocityCost K * 1)))
        (|(3/2 : ℝ)| * (turnCost K * (K*η) + 2 * (turnCost K * (K*η)))) := by
  have hb (b : Fin 2) : Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) (fun y =>
      (D.sheet v θ t).areaSign i b y * D.phase.sigma D.o ((D.sheet v θ t).Φ y) θ) 1 (K*η) := by
    obtain ⟨s,hs,he⟩ := (D.sheet v θ t).areaSign_constant i b
    simp only [he]
    exact ((D.sigma_entry v θ t ϑ).scale s).mono (by rwa [mul_one])
      (mul_le_of_le_one_left D.size_mul.1 hs)
  simp only [(D.sheet v θ t).curvatureXi_entry]
  exact (((D.rho_entry v θ t ϑ).coeff (D.velocity_coefficient v θ t hϑ i)).add
    (.sum₂ fun b => (hb b).coeff (D.velocity_coefficient v θ t hϑ b))).scale (3/2)

end Prepared

end Curvature.Optical.MassiveShear
