import Curvature.Optical.InitialCap.Slab.CapIdentify

/-!
# Original faces for the moving section estimates

`st:a19-angular-heat:setting`. The choices contain those of Definition `depth:common-cap`, the
ordinary and broad constant `K_o` and the sharp constant `K_s`. The record consists of the common
buffer with its transported graphs and of the broad inputs on the same product, with the same
orientation, phases, seed and frame. It contains neither the three cap rows of the graphs nor the
condition `h ≤ K_oη`. The field on the orientation relates the graphs to the frame of the buffer.
Under the two additional conditions the record is an input of `st:fb093-1:angular-prefix`.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open FixedFace (BroadInputs FaceDirection)
open Initial.StripSelection (Frame)
open InitialCap (CommonCap CommonChoices)
open NormalData (minus plus signs)
open NormalizedPhase (AngularBasis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A}

/-- The choices of `st:a19-angular-heat:setting` before the slab, its angles and its levels. The
provisional lapse threshold is `Lapse.provisionalThreshold Λ` and the ordinary witnesses are
`ordinaryThreshold K_o Λ` and `ordinaryCost K_o Λ`, so they are functions of the choices. -/
structure FaceChoices (p : Initial.Annulus.Parameters A) extends CommonChoices p where
  /-- The common ordinary and broad constant. -/
  Ko : ℝ
  one_le_Ko : 1 ≤ Ko
  /-- The sharp constant. The factor `√Λ` covers the conversion of a cap block to area. -/
  Ks : ℝ
  sharp_ge : max K₀ (max par.Λ (√par.Λ * Ccap)) ≤ Ks

namespace FaceChoices

variable (P : FaceChoices p)

theorem bounds : P.K₀ ≤ P.Ks ∧ P.par.Λ ≤ P.Ks ∧ √P.par.Λ * P.Ccap ≤ P.Ks :=
  ⟨(le_max_left _ _).trans P.sharp_ge,
    ((le_max_left _ _).trans (le_max_right _ _)).trans P.sharp_ge,
    ((le_max_right _ _).trans (le_max_right _ _)).trans P.sharp_ge⟩

theorem one_le_Ks : 1 ≤ P.Ks := P.one_le_K₀.trans P.bounds.1

theorem cap_le : P.Ccap ≤ P.Ks :=
  (le_mul_of_one_le_left (zero_le_one.trans P.one_le_Ccap)
    (Real.one_le_sqrt.mpr P.par.ellipticity)).trans P.bounds.2.2

/-- The choices of the angular prefix at `K_b = K_o` with the same preparation, profiles and
angular cap witnesses. -/
def angularChoices : AngularChoices p := P.toCommonChoices.angular P.one_le_Ks P.one_le_Ko

/-- The two constants can be taken as large as desired, after all the other choices. -/
theorem exists_choices (Q : CommonChoices p) (K K' : ℝ) :
    ∃ P : FaceChoices p, P.toCommonChoices = Q ∧ K ≤ P.Ko ∧ K' ≤ P.Ks :=
  ⟨⟨Q,max 1 K,le_max_left _ _,max (max Q.K₀ (max Q.par.Λ (√Q.par.Λ * Q.Ccap))) K',
    le_max_left _ _⟩,rfl,le_max_right _ _,le_max_right _ _⟩

end FaceChoices

/-- The records (P), (B) and the graphs of `st:a19-angular-heat:setting` on one oriented product. -/
structure FaceRecord (P : FaceChoices p) (S h η : ℝ) extends
    CommonCap P.toCommonChoices S h η where
  /-- (B). The slab and face record at `(K_o,Λ,S,h,η)`. -/
  broad : BroadInputs P.Ko P.par.Λ S h η
  /-- The broad record has the metric of the buffer on `[0,S] × ℝ³`. -/
  product : SameSlab broad.slab.product buffer.slab
  /-- The angle independent frame of the broad record is the one of the buffer. -/
  frame : ∀ t ∈ Icc 0 S, ∀ (x : Space) (i : Fin 4),
    broad.slab.frame (t,x) i = buffer.frame.vec i (t,x)
  /-- The orientation of the graphs is the one of this frame. -/
  orientation : ∀ σ w, ∀ t ∈ Icc 0 S, ∀ x : Space,
    (graph.branch σ w).o.fibre (t,x) = (broad.slab.frame (t,x)).orientation
  /-- The signed phases of the broad record are `u₋` and `u₊`. -/
  phases : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    broad.u minus (t,x,θ) = buffer.u (t,x,θ) ∧ broad.u plus (t,x,θ) = buffer.plus (t,x,θ)
  /-- The chart seed is `a₀(x,ω) = -U₀(x,-ω)`. -/
  seed : ∀ (x : Space) (θ : Sphere),
    broad.seed (x,θ) = -P.seed.U buffer.cap buffer.cap_size Frame.standard (x,-θ)

namespace FaceRecord

variable {P : FaceChoices p} {S h η : ℝ} (D : FaceRecord P S h η)

/-- The face of the increasing phase `u₋` at the level z of `U = -u₋` with a unit direction. -/
def direction (θ : Sphere) (z : ℝ) (a : AngularBasis θ) (e : planeAt θ) (he : ‖e‖ = 1) :
    FaceDirection P.Ko P.par.Λ S h η :=
  { D.broad with σ := minus, θ := θ, level := z, a := a, v := e, unit := he }

/-- The bounds `normalCap` and `angularCap` on every initial section of `u₋` in every unit
direction, with the essential supremum on the cap and the physical area. -/
def AngularCaps : Prop :=
  ∀ (θ : Sphere) (z : ℝ) (a : AngularBasis θ) (e : planeAt θ) (he : ‖e‖ = 1),
    (D.direction θ z a e he).capNorm ⊤ .W ≤ ENNReal.ofReal P.Ko ∧
      (D.direction θ z a e he).capNorm ⊤ .p + ((D.direction θ z a e he).capNorm 2 .C +
        (D.direction θ z a e he).capNorm 2 .Z) ≤ ENNReal.ofReal (P.Ko*η)

end FaceRecord

/-- **Definition** `st:a19-angular-heat:setting`. -/
structure FaceInput (P : FaceChoices p) (S h η : ℝ) extends FaceRecord P S h η where
  angularCaps : toFaceRecord.AngularCaps

namespace FaceInput

variable {P : FaceChoices p} {S h η : ℝ} (D : FaceInput P S h η)

/-- The three cap rows of all graphs with the bound `C_cap·a` at the actual size a. -/
def CapRows : Prop :=
  ∀ σ w z, Bootstrap.CapFields.Rows ((D.graph.branch σ w).P₀ z) ((D.graph.branch σ w).cap z)
    P.seed.heat P.Ccap D.capSizeValue

theorem capSize_mem : D.capSizeValue ∈ Icc 0 η :=
  ⟨ENNReal.toReal_nonneg,D.capSize.trans (min_le_right _ _)⟩

theorem cap_cost : P.Ccap * D.capSizeValue ≤ P.Ks * η :=
  (mul_le_mul_of_nonneg_right P.cap_le D.capSize_mem.1).trans
    (mul_le_mul_of_nonneg_left D.capSize_mem.2 (zero_le_one.trans P.one_le_Ks))

variable {D} in
/-- The graphs with their cap rows are a sharp prefix of positive duration at `K_s`. -/
def CapRows.positive (H : D.CapRows) : Bootstrap.Positive P.seed.heat P.Ks h η S :=
  D.graph.positive P.bounds.2.1 P.bounds.1 D.size.1.le
    fun σ w z => (H σ w z).bounds rfl D.cap_cost

variable {D} in
/-- (S) at `K_s`, without the sharp theorem. -/
def CapRows.sharp (H : D.CapRows) : Bootstrap.Prefix P.seed.fourier P.seed.heat P.Ks h η S where
  one := P.one_le_Ks
  ray := ⟨D.chart.1,D.chart.2.trans (by norm_num)⟩
  size := ⟨D.size.1.le,D.size.2⟩
  time := ⟨D.time.1.le,D.time.2⟩
  positive _ := H.positive
  singleton h₀ := absurd h₀ D.time.1.ne'

/-- If `h ≤ K_oη` and the three cap rows hold with the bound `C_cap·a`, the data are a full input of
`st:fb093-1:angular-prefix` at `K_b = K_o` with the actual size a. The buffer, the broad record and
the graphs are the given ones. -/
def toPrefix (hh : h ≤ P.Ko*η) (H : D.CapRows) : AngularPrefix P.angularChoices S h η where
  time := D.time
  size := D.size
  chart := ⟨D.chart.1,le_min hh D.chart.2⟩
  buffer := D.buffer
  capSize := D.capSize
  angularTest θ v T := by
    have h := D.angular_test θ v T
    rw [← P.toCommonChoices.angular_radius P.one_le_Ks P.one_le_Ko] at h
    exact h
  sharp := H.sharp
  broad := D.broad
  product := D.product
  frame := D.frame
  phases := D.phases
  seed := D.seed
  sharpLapse σ w t ht x := (D.graph.lapse σ w t ht x).trans (D.product.lapse (t,x) ht).symm
  sharpMetric σ w t ht x :=
    (congrFun (D.graph.metric σ w t ht) x).trans (congrFun (D.product.slices t ht) x).symm
  sharpOrientation := D.orientation
  sharpPhase σ w t ht x := by
    rcases signs σ with rfl | rfl
    · exact (D.graph.decreasing w t ht x).trans (D.phases t ht x w).2.symm
    · exact (D.graph.increasing w t ht x).trans (D.phases t ht x w).1.symm
  angularCaps := D.angularCaps

theorem toPrefix_spec (hh : h ≤ P.Ko*η) (H : D.CapRows) :
    (D.toPrefix hh H).buffer = D.buffer ∧ (D.toPrefix hh H).broad = D.broad ∧
      ∀ σ w, ((D.toPrefix hh H).sharp.positive D.time.1).branch σ w =
        (D.graph.branch σ w).enlarge P.bounds.2.1 :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

end FaceInput
end Curvature.Optical.Buffer
