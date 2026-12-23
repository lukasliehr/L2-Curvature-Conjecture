import Curvature.Optical.AngularGeometry.MixedNorms
import Curvature.Optical.Buffer.Angular.OrdinaryLengths
import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.Negative.Evolution.Algebra
import Curvature.Optical.PhaseSlab.Signed

/-!
# Chart and fields for one optical face

Definition `st:fd140-1:face`. The slab with its phase is a `BufferSlab` at one angle, which is
the first half of the definition. A single phase is a family that does not depend on the angle, so
no generality is lost. The chart `Φ(t,z,y) = (t,x(t,z,y))` is a separate structure. The optical
fields are those of the jet of the phase, and the norms on a level take values in `[0,∞]`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere ChartPlane)
open Chart (Form Lin)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The pull-back `Φ(t,·)^*g_t` for `Φ(t,w) = (t,x(t,w))`. -/
def pullForm {S K : ℝ} (B : BufferSlab S K) (x : ℝ × (ℝ × R₂) → Space) (p : ℝ × (ℝ × R₂)) :
    Form (ℝ × R₂) :=
  (B.slab.slice (p.1,x p)).bilinearComp (spatialDeriv x p) (spatialDeriv x p)

/-- **Definition** `st:fd140-1:face`. The transported chart of an optical face, on the slab `B`
over `[0,S]` with metric constant `K` and the phase `u = B.phase.phase θ`. The slab has
`0 < S ≤ 1`, `1/2 ≤ n ≤ 1`, vacuum and maximal slices, `K⁻¹I ≤ g_t ≤ KI` and
`Tu = |∇u| > 0`, with local smooth extensions at the caps. -/
structure OpticalFace {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) where
  x : ℝ × (ℝ × R₂) → Space
  labels : ℝ × Space → ℝ × R₂
  smooth : Slab.Smooth (Icc 0 S) x
  labels_smooth : Slab.Smooth (Icc 0 S) labels
  left : ∀ t ∈ Icc 0 S, ∀ w, labels (t,x (t,w)) = w
  right : ∀ t ∈ Icc 0 S, ∀ y, x (t,labels (t,y)) = y
  level : ∀ t ∈ Icc 0 S, ∀ w, B.phase.phase θ (t,x (t,w)) = w.1
  velocity : ∀ t ∈ Icc 0 S, ∀ w, HasDerivWithinAt (fun s => ((s,x (s,w)) : ℝ × Space))
    (B.slab.n (t,x (t,w)) • B.phase.L (t,x (t,w)) θ) (Icc 0 S) t
  comparable : ∀ t ∈ Icc 0 S, ∀ w v : ℝ × R₂,
    K⁻¹ * (v.1^2 + ‖v.2‖^2) ≤ pullForm B x (t,w) v v ∧
      pullForm B x (t,w) v v ≤ K * (v.1^2 + ‖v.2‖^2)

/-! ### One phase as a constant family -/

section Single
variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- One smooth phase `u` on `J × ℝ³` with `Tu = |∇u| > 0`, as a family which does not depend on
the angle. -/
def constantPhase (u : ℝ × Space → ℝ) (smooth : Slab.Smooth J.carrier u)
    (equation : ∀ p : ℝ × Space, p.1 ∈ J.carrier → D.rate p u = D.length p (D.grad p u))
    (positive : ∀ p : ℝ × Space, p.1 ∈ J.carrier → 0 < D.rate p u) : SpherePhase D where
  isOpen := isOpen_univ
  u z := u (z.1,z.2.1)
  smooth χ hχ ψ _ t ht x hx θ _ := by
    have hc : ContDiffOn ℝ ∞ χ.symm χ.target :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
    have ho : IsOpen ((univ : Set ℝ) ×ˢ (χ.target ×ˢ (univ : Set ChartPlane))) :=
      isOpen_univ.prod (χ.open_target.prod isOpen_univ)
    refine Slab.Germ.precomp (f := u)
      (a := fun q : ℝ × (Space × ChartPlane) => (q.1,χ.symm q.2.1)) (smooth _ ⟨ht,mem_univ _⟩) ho
      ⟨mem_univ _,χ.map_source hx,mem_univ _⟩ ?_ fun _ hq => ⟨hq.1,mem_univ _⟩
    exact contDiffOn_fst.prodMk (hc.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      fun _ hq => hq.2.1)
  equation p hp _ _ := equation p hp
  positive p hp _ _ := positive p hp

theorem constantPhase_phase {u : ℝ × Space → ℝ} (h₁ h₂ h₃) (θ : Sphere) :
    (constantPhase (D := D) u h₁ h₂ h₃).phase θ = u := rfl

end Single

/-! ### Fields -/

section Fields
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

/-- The tensor `χ̃(Y,Z) = χ(ΠY,ΠZ)` on slice vectors. -/
def chiTilde (p : ℝ × Space) : Form Space :=
  (B.phase.jet p θ).chi.bilinearComp (.inr ℝ ℝ Space) (.inr ℝ ℝ Space)

/-- The slice derivative `∇χ̃`, with the direction in the first slot, extended by the projection to
the slice in every slot. The spacetime extension of `χ̃` vanishes on T, so its slice derivative is
the restriction of the spacetime derivative. -/
def gradChi (p : ℝ × Space) : (ℝ × Space) [×3]→L[ℝ] ℝ :=
  pull Buffer.spatial (B.slab.covT p fun q => two (B.phase.jet q θ).chi).uncurryLeft

/-- The fields of `st:fd140-1:face` at a point of the closed slab, in the order of the text. -/
theorem fields {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    B.phase.b p θ = (B.slab.rate p (B.phase.phase θ))⁻¹ ∧
    B.phase.N p θ = ((0:ℝ),-(B.phase.b p θ • B.slab.grad p (B.phase.phase θ))) ∧
    B.phase.L p θ = B.slab.T p + B.phase.N p θ ∧ B.phase.B p θ = B.slab.T p - B.phase.N p θ ∧
    (∀ Y : ℝ × Space, Y ∈ PhaseSlab.screen B.phase p θ ↔
      Y.1 = 0 ∧ B.slab.slice p Y.2 (PhaseSlab.normal B.phase p θ) = 0) ∧
    (∀ Y ∈ PhaseSlab.screen B.phase p θ, ∀ Z ∈ PhaseSlab.screen B.phase p θ,
      (B.phase.jet p θ).gamma Y Z = B.slab.slice p Y.2 Z.2 ∧
      (B.phase.jet p θ).chi Y Z = B.slab.metric p (B.slab.cov p (fun q => B.phase.L q θ) Y) Z ∧
      PhaseSlab.chiHat B.phase p θ Y Z = (B.phase.jet p θ).chi Y Z -
        PhaseSlab.tau B.phase p θ / 2 * (B.phase.jet p θ).gamma Y Z ∧
      (B.phase.jet p θ).eta Y Z = B.slab.k p Y.2 Z.2 ∧
      (B.phase.jet p θ).kappa Y = B.slab.k p (PhaseSlab.normal B.phase p θ) Y.2 ∧
      (B.phase.jet p θ).zeta Y = (B.phase.jet p θ).kappa Y +
        diff (Time.Domain.closedInterval B.pos) (fun q => Real.log (B.phase.b q θ)) p Y) ∧
    (∀ e, PhaseSlab.ScreenFrame B.phase p θ e →
      PhaseSlab.tau B.phase p θ = ∑ a, (B.phase.jet p θ).chi (e a) (e a)) ∧
    (B.phase.jet p θ).qn = B.slab.slice p (B.slab.grad p fun q => Real.log (B.slab.n q))
      (PhaseSlab.normal B.phase p θ) ∧
    (B.phase.jet p θ).delta =
      B.slab.k p (PhaseSlab.normal B.phase p θ) (PhaseSlab.normal B.phase p θ) ∧
    (B.phase.jet p θ).d = (B.phase.jet p θ).delta - (B.phase.jet p θ).qn ∧
    (B.phase.jet p θ).nu = (B.phase.jet p θ).delta + (B.phase.jet p θ).qn ∧
    B.phase.rho p θ = 1/4 * B.slab.metric p (B.slab.Rop p (B.phase.B p θ) (B.phase.L p θ)
      (B.phase.L p θ)) (B.phase.B p θ) ∧
    (∀ Y Z : Space, chiTilde B θ p Y Z =
      (B.phase.jet p θ).chi (B.phase.proj p θ (0,Y)) (B.phase.proj p θ (0,Z))) := by
  have hθ := mem_univ θ
  have hL := B.phase.laws hp hθ
  have hs {Y : ℝ × Space} (hY : Y ∈ PhaseSlab.screen B.phase p θ) :
      Y.1 = 0 ∧ (B.phase.jet p θ).proj Y = Y :=
    ⟨((PhaseSlab.mem_screen B.phase hp hθ).mp hY).1,PhaseSlab.proj_of_mem B.phase hY⟩
  have hz {Y : ℝ × Space} (hY : Y ∈ PhaseSlab.screen B.phase p θ) : Y = ((0:ℝ),Y.2) :=
    Prod.ext (hs hY).1 rfl
  refine ⟨rfl,rfl,rfl,rfl,fun Y => ?_,fun Y hY Z hZ => ⟨?_,?_,rfl,?_,?_,?_⟩,
    fun e he => he.tau hp hθ,?_,rfl,rfl,rfl,rfl,fun Y Z => ?_⟩
  · rw [PhaseSlab.mem_screen B.phase hp hθ,PhaseSlab.dx_ker B.phase hp hθ]
  · rw [Jet.gamma_apply,(hs hY).2,(hs hZ).2]
    change B.slab.metric p Y Z = _
    rw [PhaseSlab.metric_slice,(hs hY).1,mul_zero,zero_mul,zero_add]
  · rw [Jet.chi_apply,(hs hY).2,(hs hZ).2]
    rfl
  · rw [Jet.eta_apply,(hs hY).2,(hs hZ).2]
    conv_lhs => rw [hz hY,hz hZ]
    exact B.phase.jet_k _ _
  · rw [Jet.kappa_apply,(hs hY).2]
    conv_lhs => rw [hz hY]
    exact B.phase.jet_k _ _
  · rw [Jet.zeta_apply,(hs hY).2]
    rfl
  · exact ((B.slab.grad_pair hp _ _).trans (PhaseSlab.diff_slice B.phase.smooth_logn hp B.slab
      _).symm).symm
  · exact ((hL.chi_proj_left _ _).trans (hL.chi_proj_right _ _)).symm

/-- On the open time interior `ρ` is the component `ρ` of Lemma
`st:mainresultpres:retained-null:algebra` for the signed phase `U = -u`. -/
theorem signed_rho (q : times (Time.Domain.closedInterval B.pos) × Space) :
    (PhaseSlab.signed B.phase (mem_univ θ) B.vacuum B.maximal).rho q =
      B.phase.rho (slabPoint q) θ := by
  rw [Negative.rho,PhaseSlab.signed_L,PhaseSlab.signed_B,PositivePhase.rho,div_eq_inv_mul,
    one_div]
  exact congrArg _ (B.slab.four_ambient (p := slabPoint q) q.1.property _ _ _ _)

end Fields

/-! ### Measures and norms on a level -/

namespace OpticalFace
variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} (C : OpticalFace B θ) (z : ℝ)
  {ε : Type*} [ENorm ε]

/-- The chart `Ψ(t,y) = Φ(t,z,y)` of the level `H_z`. -/
def chart (w : ℝ × R₂) : ℝ × Space := (w.1,C.x (w.1,(z,w.2)))

/-- The norm of `L²_y L^∞_t` in the transported chart, for restricted Lebesgue `dt`, Lebesgue `dy`
and the essential supremum in time. -/
def normS (F : ℝ × Space → ε) : ℝ≥0∞ := ChartNorm.S.eval S 1 fun w => ‖F (C.chart z w)‖ₑ

/-- The norm of `L^∞_y L²_t` in the transported chart, with the essential supremum in y. -/
def normQ (F : ℝ × Space → ε) : ℝ≥0∞ := ChartNorm.Q.eval S 1 fun w => ‖F (C.chart z w)‖ₑ

end OpticalFace

variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) {ε : Type*} [ENorm ε]

/-- The measure `dt dA_t` on the level `H_z = u⁻¹(z)`, with the induced area `dA_t` of
`P_t = H_z ∩ Σ_t`. -/
def measure (z : ℝ) : Measure (ℝ × Space) := PhaseSlab.face B.phase z θ

/-- The norm `‖F‖_q` of `L^q(H_z,dt dA_t)`. -/
def norm (z : ℝ) (q : ℝ≥0∞) (F : ℝ × Space → ε) : ℝ≥0∞ := eLpNorm F q (measure B θ z)

end Curvature.FIO.Face
