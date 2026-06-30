#!/usr/bin/env bash

testfiles=(SFLBasicsTest/Solution.lean SFLBasicsTest/Student.lean)

for submission_file in ${testfiles[@]}; do
    for solution_file in ${testfiles[@]}; do
        subname=$(basename -s .lean "$submission_file")
        solname=$(basename -s .lean "$solution_file")
        outfile="output/grading_run_${subname}_${solname}.txt"
        echo "Grading submission=$submission_file against solution=$solution_file, writing result output into $outfile"

        lake exe autograder --local "$submission_file" "$solution_file" > $outfile
    done
done