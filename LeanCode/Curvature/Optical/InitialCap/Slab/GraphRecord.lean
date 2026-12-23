import Curvature.Optical.Buffer.PreparedSeed
import Curvature.Optical.InitialCap.Expansion
import Curvature.Optical.InitialCap.Slab.GraphBounds

/-!
# Transported graphs over a buffer slab

The second record of Definition `depth:common-cap`. For every sign and direction there is a branch
of `st:fd112-2:prefix` with metric comparison constant `Λ`, and the fields (2)-(4) hold with the
constant `K₀`. The signed graphs `(+,ω,z)` and `(-,-ω,z)` have the same phase and the same
projection basis. Hence their initial labels, normals, induced metrics and frames agree. The
initial area density lies in `[Λ⁻¹,Λ]` since the induced metric is a restriction of the
straightened metric.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Sphere Space)
open Angular.Frequency (Sign)
open NormalData (plus minus)
open Sharp (X)

namespace Bootstrap.Branch

section Metric
variable {Λ s : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch Λ s σ w₀) (z : ℝ)

/-- The initial density of the graph labels lies in `[Λ⁻¹,Λ]`. -/
theorem density_range (y : X) :
    (B.geometry z).J (0,y) ∈ Icc Λ⁻¹ Λ := by
  have h : (B.geometry z).J (0,y) = (B.P₀ z).ρ y := by
    rw [Hodge.Geometry.J,Hodge.Geometry.gram,Heat.Plane.Comparable.ρ]
    exact congrArg (fun m => √(Matrix.det m)) ((B.P₀ z).gram_eq y)
  rw [h]
  exact (B.P₀ z).density y

/-- The slice metric in normal labels as a form on ℝ³. -/
def spatialForm (t : ℝ) (x : Space) : Space →L[ℝ] Space →L[ℝ] ℝ := B.d.ambient.h t x

/-- The induced metric in graph labels is the restriction of the straightened metric. -/
theorem induced_metric {t : ℝ} (ht : t ∈ Icc 0 s) (y v w : X) :
    (B.geometry z).γ (t,y) v w = B.spatialForm t (B.x (t,z,y))
      (fderiv ℝ (fun q => B.x (t,q)) (z,y) (0,v))
      (fderiv ℝ (fun q => B.x (t,q)) (z,y) (0,w)) := by
  change (B.transport z).γ (t,y) v w = _
  rw [Transported.γ_apply,Transported.Z]
  erw [B.face_deriv z ht y v,B.face_deriv z ht y w]
  rfl

end Metric

/-! ## Two branches with the same signed phase -/

section Partner
variable {Λ s : ℝ} {σ σ' : Sign} {w w' : Sphere}

/-- Two branches with the same product, the same signed phase and the same projection basis. -/
structure Partner (B : Branch Λ s σ w) (B' : Branch Λ s σ' w') : Prop where
  phase : ∀ t ∈ Icc 0 s, ∀ x : Space, B.d.U (t,x) = B'.d.U (t,x)
  lapse : ∀ t ∈ Icc 0 s, ∀ x : Space, B.d.ambient.n (t,x) = B'.d.ambient.n (t,x)
  metric : ∀ t ∈ Icc 0 s, B.d.ambient.h t = B'.d.ambient.h t
  axes : ∀ i, B.axes.a i = B'.axes.a i

namespace Partner
variable {B : Branch Λ s σ w} {B' : Branch Λ s σ' w'} (H : Partner B B')
include H

/-- The normals of the two graphs agree on the closed slab. -/
theorem normal {t : ℝ} (ht : t ∈ Icc 0 s) (x : Space) :
    B.d.b (t,x) = B'.d.b (t,x) ∧ B.d.V (t,x) = B'.d.V (t,x) := by
  have hU : B.d.TU (t,x) = B'.d.TU (t,x) := by
    rw [ClosedData.TU,ClosedData.TU,H.lapse t ht x]
    exact congrArg _ (derivWithin_congr (fun r hr => H.phase r hr x) (H.phase t ht x))
  have hb : B.d.b (t,x) = B'.d.b (t,x) := by rw [ClosedData.b,ClosedData.b,hU]
  have hg : B.d.gradU (t,x) = B'.d.gradU (t,x) := by
    change gradient 𝓘(ℝ,Space) (B.d.ambient.h t) (fun y => B.d.U (t,y)) x =
      gradient 𝓘(ℝ,Space) (B'.d.ambient.h t) (fun y => B'.d.U (t,y)) x
    rw [H.metric t ht,funext (H.phase t ht)]
  refine ⟨hb,?_⟩
  rw [ClosedData.V,ClosedData.V,hb,hg]

/-- The projection labels at time zero describe the same points. -/
theorem point (q : Labels) : B.x (0,q) = B'.x (0,q) := by
  have hz : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr B.time.1.le
  obtain ⟨r,hr⟩ := (B'.slice_bijective hz).2 (B.x (0,q))
  have h₁ : r.1 = q.1 := by
    rw [← B'.phase 0 hz r,← B.phase 0 hz q,H.phase 0 hz]
    exact congrArg (fun x => B'.d.U (0,x)) hr
  have h₂ : r.2 = q.2 := by
    ext i
    have h := B'.graph r.1 r.2 i
    have h' := B.graph q.1 q.2 i
    rw [H.axes i] at h'
    exact h.symm.trans ((congrArg (fun x : Space => ⟪x,B'.axes.a i⟫) hr).trans h')
  rw [← hr]
  exact congrArg (fun q => B'.x (0,q)) (Prod.ext h₁ h₂)

/-- The two initial planes agree. -/
theorem plane (z : ℝ) : B.P₀ z = B'.P₀ z := by
  have hz : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr B.time.1.le
  refine InitialCap.plane_unique fun y => Matrix.ext fun i j => ?_
  change (B.geometry z).γ (0,y) _ _ = (B'.geometry z).γ (0,y) _ _
  have hs : B.spatialForm 0 = B'.spatialForm 0 := H.metric 0 hz
  rw [induced_metric B z hz,induced_metric B' z hz,hs,H.point (z,y),funext H.point]

/-- The initial frames `γ(0)^{-1/2}∂_y` agree, in labels and as spatial vectors. -/
theorem frame (z : ℝ) (y : X) : Root.frame (B.P₀ z) y = Root.frame (B'.P₀ z) y ∧
    ∀ i, fderiv ℝ (fun q => B.x (0,q)) (z,y) (0,Root.frame (B.P₀ z) y i) =
      fderiv ℝ (fun q => B'.x (0,q)) (z,y) (0,Root.frame (B'.P₀ z) y i) := by
  rw [H.plane z,funext H.point]
  exact ⟨rfl,fun _ => rfl⟩

end Partner
end Partner
end Bootstrap.Branch

namespace InitialCap

open Bootstrap (Branch)

/-- The transported graphs over a buffer slab with increasing phase `D.u` and decreasing phase
`v`, for Definition `depth:common-cap`. All branches live on the normal product of the slab with
one orientation. The comparison constant of the slice metrics in normal and straightened labels is
`Λ`, the bounds (2)-(4) of `st:fd112-2:prefix` use `K`, `h` and `η`. -/
structure GraphRecord {S Λ : ℝ} (D : Buffer.BufferSlab S Λ) (v : NormalData.Family)
    (K h η : ℝ) where
  branch : ∀ (σ : Sign) (w : Sphere), Branch Λ S σ w
  lapse : ∀ σ w, ∀ t ∈ Icc 0 S, ∀ x : Space, (branch σ w).d.ambient.n (t,x) = D.slab.n (t,x)
  metric : ∀ σ w, ∀ t ∈ Icc 0 S, (branch σ w).d.ambient.h t = D.slab.h t
  orientation : ∀ σ w σ' w', ∀ q ∈ ClosedData.cylinder 0 S Space,
    (branch σ w).o.fibre q = (branch σ' w').o.fibre q
  increasing : ∀ w, ∀ t ∈ Icc 0 S, ∀ x : Space, (branch minus w).u (t,x) = D.u (t,x,w)
  decreasing : ∀ w, ∀ t ∈ Icc 0 S, ∀ x : Space, (branch plus w).u (t,x) = v (t,x,w)
  axes : ∀ w i, (branch plus w).axes.a i = (branch minus (-w)).axes.a i
  bounds : ∀ σ w z, (branch σ w).GraphBounds z K h η

namespace GraphRecord
variable {S Λ K h η : ℝ} {D : Buffer.BufferSlab S Λ} {v : NormalData.Family}
  (R : GraphRecord D v K h η)

/-- The signed phases are `U_- = -u_-` and `U_+ = u_+`. -/
theorem signed (w : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    (R.branch minus w).d.U (t,x) = -D.u (t,x,w) ∧ (R.branch plus w).d.U (t,x) = v (t,x,w) := by
  constructor
  · rw [← (R.branch minus w).signed,R.increasing w t ht]
    exact neg_one_mul _
  · rw [← (R.branch plus w).signed,R.decreasing w t ht]
    exact one_mul _

/-- The graphs `(+,ω)` and `(-,-ω)` have the same signed phase and the same labels. -/
theorem partner (hp : ∀ t ∈ Icc 0 S, ∀ (x : Space) (w : Sphere), D.u (t,x,w) = -v (t,x,-w))
    (w : Sphere) : (R.branch plus w).Partner (R.branch minus (-w)) where
  phase t ht x := by
    rw [(R.signed w ht x).2,(R.signed (-w) ht x).1,hp t ht x (-w),neg_neg,neg_neg]
  lapse t ht x := (R.lapse plus w t ht x).trans (R.lapse minus (-w) t ht x).symm
  metric t ht := (R.metric plus w t ht).trans (R.metric minus (-w) t ht).symm
  axes := R.axes w

/-- With the three cap rows on every level the graphs are a sharp prefix of positive duration. -/
def positive {K' : ℝ} {p : Heat.Profiles} (hΛ : Λ ≤ K') (hK : K ≤ K') (hη : 0 ≤ η)
    (hc : ∀ σ w z, Bootstrap.CapFields.Bounds (((R.branch σ w).enlarge hΛ).P₀ z)
      ((R.branch σ w).cap z) p η) : Bootstrap.Positive p K' h η S where
  branch σ w := (R.branch σ w).enlarge hΛ
  lapse σ w σ' w' q hq := (R.lapse σ w q.1 hq.1 q.2).trans (R.lapse σ' w' q.1 hq.1 q.2).symm
  metric σ w σ' w' t ht := (R.metric σ w t ht).trans (R.metric σ' w' t ht).symm
  orientation := R.orientation
  bounds σ w z := (R.bounds σ w z).bounds hΛ hK hη (hc σ w z)

end GraphRecord
end InitialCap
end Curvature.Optical
